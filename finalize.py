"""Apply the power-gap check to the remaining patterns after kernel search."""
import json
from verify import power_impossible
with open("kernel.jsonl") as source, open("certificates.jsonl", "w") as target:
    for line in source:
        d=json.loads(line)
        s=[]
        for pat in d["survivors"]:
            if power_impossible(d["M"], d["g"], pat):
                d["certificates"].append(pat+["power"])
            else:
                s.append(pat)
        d["survivors"]=s
        target.write(json.dumps(d,separators=(",",":"))+"\n")
