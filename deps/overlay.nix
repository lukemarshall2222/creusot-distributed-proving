# Overlay that adds the attribute set `dp`: the System and every pinned tool.
# It must be applied after Creusot's overlay, which provides `creusot.*` and
# `rust-bin`.
{
  pins,
  crane,
  kaniRustBin,
  workspaceRoot,
}:
final: prev:
let
  inherit (final) lib;

  # The Rust nightly that Creusot pins. The System is built with the toolchain
  # that Creusot verifies it with.
  rust-toolchain = final.creusot.mkRustToolchain (
    final.creusot.components
    ++ [
      "clippy"
      "rust-src"
      "rustfmt"
    ]
  );

  craneLib = (crane.mkLib final).overrideToolchain rust-toolchain;

  workspace = craneLib.buildPackage {
    pname = "dp";
    version = "0.0.0";
    src = craneLib.cleanCargoSource workspaceRoot;
    strictDeps = true;
    # The package is the executables. The tests are run by the `ci/` jobs,
    # with the tools and with the files of the repository that they read
    # (goal files, grammars, the requirements), which are no part of this
    # source: `cleanCargoSource` keeps Rust and Cargo files only.
    doCheck = false;
  };

  # Patches under patches/<dependency>/, in file-name order (R7.9).
  patchesOf =
    dir:
    lib.optionals (builtins.pathExists dir) (
      map (name: dir + "/${name}") (
        lib.sort lib.lessThan (
          lib.filter (lib.hasSuffix ".patch") (lib.attrNames (builtins.readDir dir))
        )
      )
    );
  why3findPatches = patchesOf ../patches/why3find;
  creusotPatches = patchesOf ../patches/creusot;
  cvc5Patches = patchesOf ../patches/cvc5;
  z3Patches = patchesOf ../patches/z3;
in
{
  # Creusot_CLI with the backend option (design decision D-4). Creusot's
  # wrapper below is built from this attribute.
  creusot = prev.creusot // {
    creusot = prev.creusot.creusot.overrideAttrs (old: {
      patches = (old.patches or [ ]) ++ creusotPatches;
    });
  };

  dp = {
    inherit rust-toolchain workspace;

    # Creusot with its Why3 framework and provers, wrapped as Creusot's flake
    # wraps its default package.
    creusot = (final.creusot.mkCreusotWrapped { isFree = false; }).override (old: {
      paths = old.paths ++ [
        final.gcc
        (final.creusot.mkRustToolchain [ ])
      ];
    });

    # Pinned by Creusot's flake.
    inherit (final.creusot)
      alt-ergo
      cvc5
      why3
      why3find
      z3
      ;

    # why3find with the dispatch-mode patch (design decision D-3). Never an
    # Unpatched_Solver kind in the Lock_File.
    why3find-dispatch = final.creusot.why3find.overrideAttrs (old: {
      name = "why3find-dispatch-${old.version}";
      patches = (old.patches or [ ]) ++ why3findPatches;
    });

    # The Sharing_Solvers (R3.1 criterion 1; design decision D-14): the
    # pinned solvers with the Lemma channel of patches/cvc5 and patches/z3.
    # Never an Unpatched_Solver kind in the Lock_File.
    cvc5-sharing = final.creusot.cvc5.overrideAttrs (old: {
      pname = "cvc5-sharing";
      patches = (old.patches or [ ]) ++ cvc5Patches;
    });
    z3-sharing = final.creusot.z3.overrideAttrs (old: {
      pname = "z3-sharing";
      patches = (old.patches or [ ]) ++ z3Patches;
    });

    # The directory that `dp-worker --sharing-solvers` takes: each
    # Sharing_Solver under the program name of the unpatched one.
    sharing-solvers = final.runCommand "dp-sharing-solvers" { } ''
      mkdir -p $out
      ln -s ${final.dp.cvc5-sharing}/bin/cvc5 $out/cvc5
      ln -s ${final.dp.z3-sharing}/bin/z3 $out/z3
    '';

    # The Certificate_Checker and the CPC signature files that Ethos loads.
    ethos = final.callPackage ./ethos.nix { pin = pins.ethos; };
    cpc-signature = final.runCommand "cpc-signature-${final.creusot.cvc5.version}" { } ''
      cp -r ${final.creusot.cvc5.src}/proofs/eo/cpc $out
    '';

    # Proof and model-checking tools.
    lean = final.lean4;

    # The executable Lean reference definitions (R7.1 criterion 5), built
    # from proofs/lean with the pinned Lean. The Lake project has no
    # dependency, so the build needs no network.
    lean-ref = final.stdenv.mkDerivation {
      pname = "dp-lean-ref";
      version = "0.0.0";
      src = workspaceRoot + "/proofs/lean";
      nativeBuildInputs = [ final.lean4 ];
      buildPhase = ''
        runHook preBuild
        export HOME=$TMPDIR
        lake build dp-lean-ref
        runHook postBuild
      '';
      installPhase = ''
        runHook preInstall
        install -Dm755 .lake/build/bin/dp-lean-ref $out/bin/dp-lean-ref
        runHook postInstall
      '';
    };
    tlc = final.tlaplus;
    apalache = final.callPackage ./apalache.nix { pin = pins.apalache; };
    kani = final.callPackage ./kani.nix {
      pin = pins.kani;
      rust-bin = kaniRustBin final;
    };
    inherit (final) cargo-mutants;

    # Interpreter and libraries of the Experiment_Runner (TB-15).
    python = final.python3.withPackages (
      ps: with ps; [
        hypothesis
        matplotlib
        numpy
        pytest
        # A ZeroMQ peer for the test of the transport
        # (crates/dp-shell/tests/zeromq.rs).
        pyzmq
        scipy
      ]
    );

    images = import ./images.nix { pkgs = final; };
  };
}
