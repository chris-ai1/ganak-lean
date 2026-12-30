"""Each round 9 trace must supply an exact answer and a diagnostic line."""
from pathlib import Path
import subprocess
cases = [
    ('ordered-word.cnf', 'wordtrace', 'models 12 projections 12 real 12 imag 0'),
    ('latin4.cnf', 'labeltrace', 'models 576 projections 576 real 576 imag 0'),
    ('latin4.cnf', 'transfertrace', 'models 576 projections 576 real 576 imag 0'),
    ('subset-labels.cnf', 'anchortrace', 'models 12 projections 12 real 12 imag 0'),
    ('optional-selectors.cnf', 'selectortrace', 'models 2 projections 2 real 2 imag 0'),
    ('optional-selectors.cnf', 'momenttrace', 'models 2 projections 2 real 2 imag 0'),
    ('hidden-choice.cnf', 'requesttrace', 'models 4 projections 3 real 3 imag 0'),
    ('hidden-choice.cnf', 'septrace', 'models 4 projections 3 real 3 imag 0'),
    ('function-and-witness.cnf', 'determinedtrace', 'models 6 projections 4 real 4 imag 0'),
    ('signed-cofactors.cnf', 'cofactortrace', 'models 120 projections 120 real 120 imag 0'),
    ('joint-units.cnf', 'commontrace', 'models 2 projections 2 real 2 imag 0'),
    ('dot-product.cnf', 'quadtrace', 'models 2016 projections 2016 real 2016 imag 0'),
    ('priced-ball.cnf', 'distancetrace', 'models 18 projections 11 real 197/81 imag -451/81'),
    ('residual-chain.cnf', 'dispatchtrace', 'models 610 projections 610 real 610 imag 0'),
    ('residual-chain.cnf', 'harvesttrace', 'models 610 projections 610 real 610 imag 0'),
    ('../tests/cnf-files/grouped_selector_count.cnf', 'hulltrace', 'models 12 projections 12 real 12 imag 0'),
]

if __name__=="__main__":
    for name,mode,want in cases:
        out=subprocess.check_output([".lake/build/bin/direct",Path("../examples")/name,"400000000",mode],text=True,timeout=120)
        lines=out.splitlines()
        assert len(lines)==2 and lines[0]==want and lines[1],(name,mode,want,lines)
        print(mode,lines[0])
    print(len(cases),"example traces passed")
