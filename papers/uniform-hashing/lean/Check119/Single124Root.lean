import Check119.Single124Poly
namespace Single124
open Polynomial Finset
variable {K L : Type} [Field K] [Field L] [DecidableEq L] {q A t : ℕ}

theorem distinctRoots (P Q : L[X]) (p : derivative P=1) (v : derivative Q=1)
    (ht : 1≤t) (deg : P.natDegree=21*t) (deg' : Q.natDegree=21*t)
    (split : P.Splits (RingHom.id L)) (ne : P-Q≠0) (small : (P-Q).natDegree≤21*t-7) :
    (∃ x : L,(P*Q^5).eval x=0 ∧ (derivative (P*Q^5)).eval x≠0) ∧
    (P*Q^5).roots.toFinset.card ≤ 42*t := by
  have sep : P.Separable := by rw [separable_def,p];exact isCoprime_one_right
  have many : P.roots.toFinset.card=21*t := by
    have h := natDegree_eq_card_roots split
    rw [map_id] at h
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep),← h,deg]
  have few := (Multiset.toFinset_card_le (m:=(P-Q).roots)).trans ((card_roots' _).trans small)
  have z : ¬ P.roots.toFinset ⊆ (P-Q).roots.toFinset := by
    intro h
    have := card_le_card h
    omega
  obtain ⟨x,inP,out⟩ := not_subset.mp z
  have px : P.eval x=0 := (mem_roots'.mp (Multiset.mem_toFinset.mp inP)).2
  have qx : Q.eval x≠0 := by
    intro bad
    apply out
    exact Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (by rw [IsRoot.def,eval_sub,px,bad,sub_zero]))
  refine ⟨⟨x,by simp [px],by simp [derivative_mul,p,px,qx]⟩,?_⟩
  have pq : P≠0 := by intro bad;rw [bad,map_zero] at p;exact zero_ne_one p
  have qq : Q≠0 := by intro bad;rw [bad,map_zero] at v;exact zero_ne_one v
  have s : (P*Q^5).roots.toFinset ⊆ P.roots.toFinset ∪ Q.roots.toFinset := by
    intro y hy
    have e : (P*Q^5).eval y=0 := (mem_roots'.mp (Multiset.mem_toFinset.mp hy)).2
    simpa [mem_roots pq,mem_roots qq,IsRoot.def] using e
  have u := (card_le_card s).trans (card_union_le _ _)
  have r := (Multiset.toFinset_card_le (m:=Q.roots)).trans (card_roots' Q)
  omega

theorem witness [CharP K 7] (ι : Fin q ≃ K) (a b : Seed q A t) (cap : A≤q*q)
    (ht : 1≤t) (h : a≠b) (f : K →+* L) (sp : ((poly ι a).map f).Splits (RingHom.id L)) :
    let W := ((poly ι a).map f)*((poly ι b).map f)^5
    (∃ x : L,W.eval x=0 ∧ (derivative W).eval x≠0) ∧
    W.roots.toFinset.card≤42*t := by
  have d := difference ι a b cap h
  have n := Polynomial.map_ne_zero (f:=f) d.1
  have g : ((poly ι a-poly ι b).map f).natDegree≤21*t-7 := by rw [natDegree_map];exact d.2
  rw [Polynomial.map_sub] at n g
  exact distinctRoots _ _ (by rw [derivative_map,slope,Polynomial.map_one])
    (by rw [derivative_map,slope,Polynomial.map_one]) ht (by rw [natDegree_map,degreeT ht])
    (by rw [natDegree_map,degreeT ht]) sp n g
end Single124
