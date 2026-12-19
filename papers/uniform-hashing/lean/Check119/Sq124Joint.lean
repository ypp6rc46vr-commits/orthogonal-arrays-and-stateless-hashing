import Check119.Sq124Fee
namespace Sq124
open Finset Polynomial StocLaw119
open Single124 (Seed num)
variable {K : Type} [Field K] {p e m n b Q A t c L F : ℕ} [NeZero A]
def exc (m b : ℕ) (u : Fin t → Fin A) := if b=0 then ∅ else chosen m b u

theorem sparse (m n b : ℕ) (Y : Seed Q A t → ℕ → ℕ) (a : Seed Q A t) :
    (exc m b a.1).card≤t ∧ ∀ i ∈ range m,i∉exc m b a.1 →
      output m n b Y a i=splitAt Q n (Y a i) := by
  by_cases h : b=0
  · simp [exc,output,state,h]
  simp only [exc,if_neg h]
  refine ⟨(valid (Nat.pos_of_ne_zero h) m a.1).2.1,?_⟩
  intro i _ hi
  simp [output,state,active,h,hi]

def table (m n b : ℕ) (Y : Seed Q A t → ℕ → ℕ) (j : Fin ((Q*A)^t)) :=
  output m n b Y ((num Q A t).symm j)

theorem joint [CharP K p] (hp : 0<p) (hn : 0<n) (hq : 0<Q)
    (ha : m*b≤A) (eq : A=Q+b) (hc : A=n*c) (ht : t≤m) (hf : 1≤F)
    (cut : F*(44*t*n+35*t*m)<m*n)
    (E x : ℕ → K) (nz : ∀ i ∈ range m,x i≠0) (inj : Set.InjOn x (range m))
    (C : Codec K Q A t L) (Y : Seed Q A t → ℕ → ℕ) (ltQ : ∀ a i,i∈range m → Y a i<Q)
    (read : ∀ a i,i∈range m → ∀ r : Fin (L+2),
      (C.T a r).eval (x i)=rho p e E (splitAt Q ((p^e)^(r.val+1)) (Y a i)))
    (restore : ∀ a a', (∀ r : Fin (L+2), r.val<L → C.T a r=C.T a' r) → a=a')
    (degree : ∀ r : Fin (L+2),r.val<L → ∃ D,band m n (p^e) t F e ((p^e)^(r.val+1)) D ∧
      ∀ a,(C.T a r).eval 0=0 ∧ (C.T a r).natDegree≤D) :
    (∀ J : Finset ℕ,J⊆range m → J.card≤t → ∀ y : ℕ → ℕ,(∀ i ∈ J,y i<n) →
      (univ.filter (fun j => ∀ i ∈ J,table m n b Y j i=y i)).card*n^J.card=(Q*A)^t) ∧
    (∀ j k,j≠k → ∀ z,n*(hits m n z (table m n b Y j) (table m n b Y k)).card≤F*(44*t*n+35*t*m)) ∧
    Function.Injective (fun j (i : Fin m) => table m n b Y j i.val) := by
  constructor
  · intro J sub small y hy
    exact rows Y hq hn ha eq hc sub small (rawLaw C x nz inj Y ltQ
      (by intro a a' i hi he r;rw [read a i hi,read a' i hi,he]) hq ht sub small) y hy
  suffices h : ∀ j k,j≠k → ∀ z,n*(hits m n z (table m n b Y j) (table m n b Y k)).card≤F*(44*t*n+35*t*m) by
    refine ⟨h,?_⟩
    intro j k eqv
    by_contra ne
    have v : hits m n 0 (table m n b Y j) (table m n b Y k)=range m := by
      unfold hits
      apply filter_true_of_mem
      intro i hi
      rw [zero_add,show table m n b Y j i=table m n b Y k i from congrFun eqv ⟨i,mem_range.mp hi⟩]
    have hh := lt_of_le_of_lt (h j k ne 0) cut
    rw [v,card_range,mul_comm] at hh
    exact lt_irrefl _ hh
  intro j k jk z
  let a := (num Q A t).symm j
  let a' := (num Q A t).symm k
  have nr : ¬ ∀ r : Fin (L+2),r.val<L → C.T a r=C.T a' r :=
    fun h => jk ((num Q A t).symm.injective (restore a a' h))
  push Not at nr
  obtain ⟨r,hr,ne⟩ := nr
  obtain ⟨D,bd,ds⟩ := degree r hr
  obtain ⟨u,l⟩ := sparse m n b Y a
  obtain ⟨v,g⟩ := sparse m n b Y a'
  apply le_trans _ (fee hf bd)
  exact collisions hp E x inj (C.T a r-C.T a' r) (sub_ne_zero.mpr ne)
    (by rw [eval_sub,(ds a).1,(ds a').1,sub_self])
    (natDegree_sub_le _ _ |>.trans (max_le (ds a).2 (ds a').2))
    (Y a) (Y a') _ _ _ _ u v l g
    (by intro i hi;rw [eval_sub,read a i hi,read a' i hi])
    hq hn (pow_pos (pow_pos hp e) _) (dvd_pow_self _ (Nat.succ_ne_zero _)) z
end Sq124
