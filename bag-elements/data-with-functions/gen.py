D='''(set-option :assume-checked true)
(declare-datatype Pb ((mkPb (pv (! Int :var z :restrict (< 0 z))))))
(declare-datatype Ib ((mkIb (iv Int))))
(datatype-invariant b Ib (< 0 (iv b)))
'''
els={'in':'Int','pb':'Pb','ib':'Ib','bi':'(Bag Ib)'}
for n,e in els.items():
    X=D+f"(declare-datatype Bx ((mkBx (bb (Bag {e})) (bf (-> Int Int)))))\n"
    q=lambda decl,a: X+"(declare-const x Int)\n"+decl+f"(assert (and (= x 0) {a}))\n(check-sat)\n(get-proof)\n"
    # sort with a function and a bag, as argument of a function
    open(f's_{n}.smt3','w').write(q("(declare-const B Bx)(declare-const F (-> Bx Int))(declare-const G (-> Int Int))","(= (@ F B) (@ G x)) (not (= (@ F B) (@ G 0)))"))
    # as a variable
    open(f'v_{n}.smt3','w').write(q("(declare-const B Bx)(declare-const G (-> Int Int))","(= (@ (bf B) x) (@ G x)) (not (= (@ (bf B) 0) (@ G 0)))"))
    # as a tuple next to a function argument
    open(f't_{n}.smt3','w').write(D+f"(declare-const x Int)(declare-const W (Bag {e}))(declare-const H (-> Int Int))(declare-const F (-> (Bag {e}) (-> Int Int) Int))(assert (and (= x 0) (= (@ F W H) x) (not (= (@ F W H) 0))))\n(check-sat)\n(get-proof)\n")
