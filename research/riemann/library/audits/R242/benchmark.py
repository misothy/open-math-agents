"""Compare actual emitted clause/gate counts, not solver timings."""
import importlib.util
import sys
from pathlib import Path
import audit as new

old_path=Path(__file__).resolve().parents[1]/'R241'/'overlap_audit.py'
# R241 imports its own audit.sat. For build-only comparison it is unused.
spec=importlib.util.spec_from_file_location('r241_overlap',old_path)
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
for n,h,t,p,s in [(8,4,16,19,19),(16,4,16,19,19),(32,8,64,283,67),(32,8,256,283,283)]:
    a,b=old.build(h,n//h,t,p); c,_,_=new.build(n,h,t,p,s)
    print(n,h,t,'old',a.size-n,len(a.F),'new',c.size-n,len(c.F))
