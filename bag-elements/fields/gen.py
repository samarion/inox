P='''(set-option :assume-checked true)
(declare-datatypes ((Opt 1)) ((par (T) ((None) (Some (val T))))))
(declare-datatypes ((Bt 1)) ((par (T) ((mkBt (tb (Bag T)) (tf (-> T T)))))))
(declare-datatype Bp ((mkBp (pb (Bag Int)) (pf (-> (! Int :var z :restrict (< 0 z)) (! Int :var y :restrict (< 0 y)))))))
(declare-datatype Bpp ((mkBpp (qf (-> (-> (! Int :var z :restrict (< 0 z)) (! Int :var y :restrict (< 0 y))) Int)) (qb (Bag Int)))))
(declare-const x Int)
'''
E={}
# sorts with refined function fields as arguments of functions
for s in ['Bp','Bpp','(Bt Int)','(Bt (! Int :var z :restrict (< 0 z)))','(Opt Bp)']:
    n=s.replace('(','').replace(')','').replace(' ','_')[:8].strip('_').lower()
    if '!' in s: n='bt_pos'
    E['v_'+n]=f"(declare-const c (Bag Int))(declare-const B {s})(declare-const G (-> {s} Int))(assert (and (= x (bag.multiplicity 1 c)) (<= (+ (@ G B) 1) (@ G B))))\n"
    E['q_'+n]=f"(declare-const c (Bag Int))(declare-const G (-> {s} Int))(assert (and (= x (bag.multiplicity 1 c)) (forall ((B {s})) (< (@ G B) 0)) (exists ((B {s})) (< 0 (@ G B)))))\n"
# generic functions with refined function parameters
E['p_ref']='''(declare-const c (Bag Int))
(define-fun-rec (par (T) (ap ((f (-> (! Int :var z :restrict (< 0 z)) T)) (b (Bag T))) Int (bag.multiplicity (@ f 1) b))))
(declare-const F (-> (! Int :var z :restrict (< 0 z)) Int))(assert (and (= x (ap F c)) (< (ap F c) 0)))
'''
for k,v in E.items(): open(k+'.smt3','w').write(P+v+"(check-sat)\n(get-proof)\n")
