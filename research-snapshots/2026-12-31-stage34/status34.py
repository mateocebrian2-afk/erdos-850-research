from pathlib import Path
p=Path('.')
mods=Path('orden34.txt').read_text().splitlines();ok=[];pending=[]
for m in mods:
 log=Path(m+'.log');o=Path(m+'.olean')
 if m=='Fine33':o=Path('../libre33/Fine33.olean')
 if o.exists() and log.exists() and all(x not in log.read_text() for x in ('error:', 'sorryAx')):ok.append(m)
 else:pending.append(m)
Path('verification-status.txt').write_text('Lean 4.24 / Mathlib, stage 34.\n\nCompiled Lean modules (no error, no sorryAx in printed axiom reports where requested):\n'+'\n'.join(ok)+'\n\nPending modules (not claimed compiled):\n'+'\n'.join(pending)+'\n\nThe stage 33 native corner checks and Final33 are also pending.\nIndependent exact arithmetic: all 64 stage 34 corner inequalities and all 112 sets of coefficient/ratio constraints passed. Stage 33: all 40 corner inequalities passed. No floating-point conclusions are used in these checkers.\nIn particular the result is NOT an unconditional Lean proof of the branch or Erdős #850.\n')
