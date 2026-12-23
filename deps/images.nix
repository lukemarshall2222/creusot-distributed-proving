# OCI images of the integration cluster (design: Integration tests): one
# Coordinator, one Lemma_Pool and Workers. Linux only.
{ pkgs }:
let
  inherit (pkgs) dp;

  mkImage =
    name: contents:
    pkgs.dockerTools.buildLayeredImage {
      inherit name;
      tag = "pinned";
      contents = [ dp.workspace ] ++ contents;
      config.Entrypoint = [ "${dp.workspace}/bin/${name}" ];
    };
in
{
  image-coordinator = mkImage "dp-coordinator" [ ];
  image-pool = mkImage "dp-pool" [ ];

  # A Worker starts solvers itself and uses why3find's prover configuration
  # and Calibration through the bridge (D-3, D-16). The Sharing_Solvers are
  # in a directory of their own (`dp-worker --sharing-solvers
  # /sharing-solvers`): they have the program names of the unpatched ones.
  image-worker = mkImage "dp-worker" [
    dp.alt-ergo
    dp.cvc5
    dp.why3
    dp.why3find-dispatch
    dp.z3
    (pkgs.runCommand "dp-sharing-solvers-root" { } ''
      mkdir -p $out
      ln -s ${dp.sharing-solvers} $out/sharing-solvers
    '')
  ];
}
