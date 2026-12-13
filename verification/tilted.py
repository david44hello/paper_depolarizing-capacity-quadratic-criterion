"""Exact three-qubit certificate with a parity-preserving perturbation."""
# version 0.10 - Standard library only. Two rational input rays and a direct operator test.
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import lcm
from pathlib import Path

INDEX=range(8)

def transpose(matrix):
    return list(map(list,zip(*matrix)))

def dot(left,right):
    return sum(first*second for first,second in zip(left,right))

def multiply(left,right):
    columns=transpose(right)
    return [[dot(row,col) for col in columns] for row in left]

def outer(left,right):
    return [[first*second for second in right] for first in left]

def apply(matrix,num,den):
    """Return (2 den)^3 times the self-adjoint depolarization of matrix."""
    output=[list(row) for row in matrix]
    for mask in (1,2,4):
        output=[[(2*num*output[row][col]+
                  ((den-num)*(output[row][col]+output[row^mask][col^mask])
                   if (row^col)&mask==0 else 0)) for col in INDEX] for row in INDEX]
    return output

def eliminate(rho,cross):
    """Solve rho W + W rho = cross with exact real rational arithmetic."""
    pairs=list(product(INDEX,repeat=2))
    rows=[[Fraction((rho[first][row] if col==second else 0)+
                    (rho[col][second] if row==first else 0))
           for row,col in pairs]+[Fraction(cross[first][second])] for first,second in pairs]
    for index,line in enumerate(rows):
        assert line[index]>0
        rows[index]=[entry/line[index] for entry in line]
        for pos,other in enumerate(rows):
            if index!=pos and other[index]:
                rows[pos]=[entry-other[index]*pivot for entry,pivot in zip(other,rows[index])]
    scale=lcm(*(row[-1].denominator for row in rows))
    return [[int(rows[8*row+col][-1]*scale) for col in INDEX] for row in INDEX],scale

def certify(error,base,tangent,display=False):
    visibility=1-4*error/3
    num,den=visibility.numerator,visibility.denominator
    scale=(2*den)**3
    assert dot(base,tangent)==0
    rho=apply(outer(base,base),num,den)
    cross=apply(outer(tangent,base),num,den)
    witness,factor=eliminate(rho,cross)
    left,right=multiply(rho,witness),multiply(witness,rho)
    assert all(left[row][col]+right[row][col]==factor*cross[row][col] for row,col in product(INDEX,repeat=2))
    gain=sum(dot(first,second) for first,second in zip(witness,cross))
    cost=gain*factor
    ratio=Fraction(gain**2,scale*cost*dot(tangent,tangent))
    # Direct independent sign for Z=W^T. No normalization of the input ray is required.
    pulled=[dot(row,base) for row in apply(witness,num,den)]
    high,low=multiply(witness,transpose(witness)),multiply(transpose(witness),witness)
    rhs=sum(dot(row,other)+dot(col,other) for row,col,other in zip(high,low,rho))
    assert rhs==cost
    margin=2*dot(pulled,pulled)-scale*rhs
    assert dot(tangent,tangent)*dot(pulled,pulled)>=gain**2
    assert margin>0 or ratio<=Fraction(1,2)
    if display:
        print("visibility",visibility,"operator margin",margin)
        print("R",ratio,"R minus 1/2",float(ratio-Fraction(1,2)))
    print("p",error,"strict pair",ratio>Fraction(1,2),"operator",margin>0)
    return ratio

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("SHA256",sha256(Path(__file__).read_bytes()).hexdigest())
    new_error=Fraction(22139222,100000000)
    base=[0,52,52,0,52,0,0,5]
    tangent=[-5,0,0,72,0,72,72,0]
    half=Fraction(1,2)
    state=[0,1,1,0,1,0,0,0]
    assert certify(new_error,state,state[::-1])<half
    assert certify(Fraction(1,4),base,tangent)<half
    assert certify(new_error,base,tangent,True)>half
    print("PASS")

if __name__=="__main__":
    main()
