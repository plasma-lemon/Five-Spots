"""Run the tests without Python optimization and fail on the first assertion error."""
import subprocess,sys
from pathlib import Path
if __name__=='__main__':
    if not __debug__ or sys.version_info<(3,10):
        raise SystemExit('Use Python 3.10 or higher with assertions enabled.')
    here=Path(__file__).resolve().parent
    for script in ['adversary.py','supports.py','remaining.py','pairs.py','mixed.py','threshold.py']:
        print('Running',script,flush=True)
        subprocess.run([sys.executable,'-B','-u',script],cwd=here,check=True)
    print('All finite tests passed. No claim of formal verification or priority.')
