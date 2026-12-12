"""`python3 eval/scripts/corpus_hardness …`: see `measure.py`."""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import measure  # noqa: E402

sys.exit(measure.main())
