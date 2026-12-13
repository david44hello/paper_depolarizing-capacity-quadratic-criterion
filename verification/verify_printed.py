"""Read the printed integer witness and check it by a direct Pauli sum."""
# version 0.10 - Independent exact verification of the manuscript using standard Python.
import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import re

INDICES=range(8)

def dot(first,second):
    return sum(left*right for left,right in zip(first,second,strict=True))

def pauli(matrix,numerator,denominator):
    """Return (4 b)^3 times the output by applying all 64 Pauli conjugations."""
    output=[[0]*8 for _ in INDICES]
    for flip,phase in product(INDICES,repeat=2):
        errors=(flip|phase).bit_count()
        weight=(denominator+3*numerator)**(3-errors)*(denominator-numerator)**errors
        for row,col in product(INDICES,repeat=2):
            sign=(-1)**((row^col)&phase).bit_count()
            output[row][col]+=weight*sign*matrix[row^flip][col^flip]
    return output

def read(section):
    text=section.read_text()
    chunk=text.split(r"W=\begin{pmatrix}",1)[1].split(r"\end{pmatrix}",1)[0].strip()
    matrix=[list(map(int,line.strip().rstrip("\\").split("&"))) for line in chunk.splitlines()]
    assert len(matrix)==8 and all(len(row)==8 for row in matrix)
    base,tangent=[list(map(int,re.search(name+r"=\(([-,\d]+)\)\^T",text).group(1).split(",")))
                  for name in ("U","V")]
    assert dot(base,tangent)==0 and dot(tangent,tangent)==15577
    assert "26430389" in text and "37500000" in text and "11069611" in text
    return base,tangent,matrix,text

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--test",type=Path,required=True)
    section=parser.parse_args().test
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("printed SHA256",sha256(section.read_bytes()).hexdigest())
    base,tangent,matrix,text=read(section)
    num,den=26430389,37500000
    assert 3*(den-num)*50000000==4*den*11069611
    columns=list(zip(*matrix))
    cost_matrix=[[dot(matrix[row],matrix[col])+dot(columns[row],columns[col]) for col in INDICES]
                 for row in INDICES]
    image=pauli(matrix,num,den)
    charge=pauli(cost_matrix,num,den)
    gain=dot(tangent,[dot(row,base) for row in image])
    cost=dot(base,[dot(row,base) for row in charge])
    margin=2*gain**2-dot(tangent,tangent)*(4*den)**3*cost
    for value,factor in [(gain,8),(cost,8),(margin,64)]:
        assert value>0 and value%factor==0 and str(value//factor) in text
        print(value//factor)
    print("PASS")

if __name__=="__main__":
    main()
