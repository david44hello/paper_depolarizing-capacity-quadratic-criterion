"""Parity-resolved three-qubit transition verification. Use Python 3 with --test."""
# version 0.10 - Schur coefficients, unnormalized Dicke bases and a two-by-two Cayley-Hamilton inverse.
import argparse
import hashlib
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path


def block(width, t, ket, bra):
    """Image of ket times bra transpose in the unnormalized symmetric power."""
    keep, flip = (1 + t) / 2, (1 - t) / 2
    removed = 3 - width
    # Entries list the coefficient, ket and bra weights, then output row and column.
    terms = [(keep,0,0,0,0), (flip,1,1,0,0), (t,1,0,1,0),
             (t,0,1,0,1), (flip,0,0,1,1), (keep,1,1,1,1)]
    result = [[F(0)] * (width + 1) for _ in range(width + 1)]
    for word in product(terms, repeat=width):
        values, inputs, duals, rows, cols = zip(*word)
        row, col = sum(rows), sum(cols)
        amplitude = prod(values) * (keep*flip)**(removed//2) / comb(width,row)
        for offset in range(removed + 1):
            result[row][col] += (amplitude * comb(removed,offset)
                                 * ket[sum(inputs)+offset] * bra[sum(duals)+offset])
    return result


def linear(left, alpha, right, beta):
    return [[alpha*x + beta*y for x,y in zip(first,second)]
            for first,second in zip(left,right)]


def multiply(left, right):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*right)] for row in left]


def trace(matrix):
    return sum(row[idx] for idx,row in enumerate(matrix))


def inverse(matrix):
    (aa,ab),(ba,bb) = matrix
    determinant = aa*bb - ab*ba
    assert determinant > 0
    return [[bb/determinant,-ab/determinant],[-ba/determinant,aa/determinant]]


def solve(left, right, cross):
    """Solve left W + W right = cross by the characteristic polynomial of right."""
    if len(left) == 1:
        return [[cross[0][0] / (left[0][0] + right[0][0])]]
    adj = linear([[1,0],[0,1]], trace(right), right, -1)
    lhs = linear(multiply(left,left), 1, left, trace(right))
    lhs = linear(lhs, 1, multiply(right,adj), 1)
    rhs = linear(multiply(left,cross), 1, multiply(cross,adj), 1)
    return multiply(inverse(lhs),rhs)


def restrict(matrix, rows, cols):
    return [[matrix[row][col] for col in cols] for row in rows]


def contribution(width, rho, transition, parity):
    rows = range(parity,width+1,2)
    cols = range(1-parity,width+1,2)
    left, right = restrict(rho,rows,rows), restrict(rho,cols,cols)
    cross = restrict(transition,rows,cols)
    witness = solve(left,right,cross)
    assert linear(multiply(left,witness), 1, multiply(witness,right), 1) == cross
    return sum(cross[i][j] * witness[i][j] * comb(width,row) / comb(width,col)
               for i,row in enumerate(rows) for j,col in enumerate(cols))


def norm_squared(vector):
    return sum(comb(3,index)*value**2 for index,value in enumerate(vector))


def evaluate(error, base, tangent):
    assert base[0] == base[2] == tangent[1] == tangent[3] == 0
    t = 1 - 4*error/3
    total, base_trace = F(0), F(0)
    for width,multiplicity in ((3,1),(1,2)):
        rho = block(width,t,base,base)
        transition = block(width,t,tangent,base)
        base_trace += multiplicity * trace(rho)
        for row,col in product(range(width+1),repeat=2):
            assert not (rho[row][col] if (row-col)%2 else transition[row][col])
            assert rho[row][col]*comb(width,row) == rho[col][row]*comb(width,col)
        total += multiplicity * sum(contribution(width,rho,transition,p) for p in (0,1))
    assert base_trace == norm_squared(base)
    return total / norm_squared(tangent)


def tests():
    point = F(11069611,50000000)
    half = F(1,2)
    base, tangent = (0,52,0,5), (-5,0,72,0)
    score = evaluate(point,base,tangent)
    print("SHA256",hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print("Pauli error",point,"R",score,"R minus half",score-half)
    for error in (F(1,4),point,F(3,40)):
        square = (1-4*error/3)**2
        numerator = 320*square**5+776*square**4+752*square**3+195*square**2-234*square-81
        denominator = 9*(1+3*square)*(16*square**2+23*square+9)
        plain = evaluate(error,(0,1,0,0),(0,0,1,0))
        assert 2*plain-1 == numerator/denominator
    assert evaluate(point,(0,1,0,0),(0,0,1,0)) < half
    assert evaluate(F(1,4),base,tangent) < half
    assert evaluate(point,tuple(-3*x for x in base),tuple(2*x for x in tangent)) == score
    assert F(2576179,10**15) < score-half < F(2576180,10**15)
    print("PASS")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Tests require assertions")
    tests()


if __name__ == "__main__":
    main()
