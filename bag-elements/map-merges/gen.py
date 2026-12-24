# Samples of merges of maps next to bags, of each kind of keys and values that the
# proof's limits name. Each asserts that a merge at a key of the mask isn't the first
# map's value there, next to a bag; t_ files are under --assume-checked (total functions).
P='''(declare-datatype Ib ((mkIb (iv Int))))
(datatype-invariant b Ib (< 0 (iv b)))
(declare-datatype Pl ((mkPl (pa Int) (pb Bool))))
(declare-datatypes ((Opt 1)) ((par (T) ((None) (Some (val T))))))
(declare-const c (Bag Int))
(declare-const x Int)
'''
def merge(K, V, cmp='='):
    return f'''(declare-const s (Set {K}))(declare-const m1 (Array {K} {V}))(declare-const m2 (Array {K} {V}))(declare-const k {K})
(assert (and (= x (bag.multiplicity 1 c)) (member k s) (not ({cmp} (select (map.merge s m1 m2) k) (select m1 k)))))
'''
E={}
# values
E['v_int']=merge('Int','Int')
E['v_fun']=merge('Int','(-> Int Int)').replace('(not (= (select (map.merge s m1 m2) k) (select m1 k)))',
    '(not (= (@ (select (map.merge s m1 m2) k) 0) (@ (select m1 k) 0)))')
E['v_optfun']=merge('Int','(Opt (-> Int Int))').replace('(not (= (select (map.merge s m1 m2) k) (select m1 k)))',
    '(not (= ((_ is Some) (select (map.merge s m1 m2) k)) ((_ is Some) (select m1 k))))')
E['v_bag']=merge('Int','(Bag Int)')
E['v_inv']=merge('Int','Ib')
E['v_plain']=merge('Int','Pl')
E['v_opt']=merge('Int','(Opt Int)')
E['v_tup']=merge('Int','(Tuple Int Bool)')
E['v_set']=merge('Int','(Set Int)')
E['v_map']=merge('Int','(Array Int Int)')
E['v_optbag']=merge('Int','(Opt (Bag Int))')
# keys
E['k_bool']=merge('Bool','Int')
E['k_inv']=merge('Ib','Int')
E['k_plain']=merge('Pl','Int')
E['k_opt']=merge('(Opt Int)','Int')
E['k_tup']=merge('(Tuple Int Bool)','Int')
E['k_set']=merge('(Set Int)','Int')
E['k_bag']=merge('(Bag Int)','Int')
# type parameters
E['p_decl']='(declare-type K ())\n(declare-type V ())\n'+merge('K','V')
E['p_fun']='''(define-fun-rec (par (K V) (mg ((s (Set K)) (m1 (Array K V)) (m2 (Array K V)) (k K)) V (select (map.merge s m1 m2) k))))
(declare-const s (Set Int))(declare-const m1 (Array Int Int))(declare-const m2 (Array Int Int))(declare-const k Int)
(assert (and (= x (bag.multiplicity 1 c)) (member k s) (not (= (mg s m1 m2 k) (select m1 k)))))
'''
for k,v in E.items():
    open(k+'.smt3','w').write(P+v+"(check-sat)\n(get-proof)\n")
    open('t_'+k+'.smt3','w').write("(set-option :assume-checked true)\n"+P+v+"(check-sat)\n(get-proof)\n")
