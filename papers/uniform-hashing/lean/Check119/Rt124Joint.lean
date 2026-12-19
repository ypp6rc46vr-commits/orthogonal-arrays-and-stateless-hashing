import Check119.Rt124Cost
namespace Rt124
open Finset StocLaw119
open Single124 (num Seed centered delta state valid identity)
noncomputable section
variable {K : Type} [Field K] {q A R m t : ℕ} [NeZero A] [NeZero R]
variable (e : ℕ) (I : Fin R ↪ K) (ι : Fin q ≃ K) (x : ℕ → K)

def raw6 (a : Seed q A t) (i : ℕ) := (ι.symm (T e I ι a.1 a.2 (x i))).val%6
def table (m : ℕ) (a : Seed q A t) := output e I m ι x (fun v => (ι.symm v).val%6) a

theorem exceptional (a b : Seed q A t) (hm : 1≤m) (d : ℕ) :
    |(delta m (table e I ι x m a) (table e I ι x m b) d-1/6)*m -
      ∑ i ∈ range m,centered (raw6 e I ι x a i) (raw6 e I ι x b i) d|≤2*t := by
  let S := chosen m 5 a.1 ∪ chosen m 5 b.1
  have c : S.card ≤ 2*t := (card_union_le _ _).trans
    ((Nat.add_le_add (valid m a.1).2.1 (valid m b.1).2.1).trans (by omega))
  let f : Seed q A t → ℕ → ℕ := table e I ι x m
  have r : (delta m (f a) (f b) d-1/6)*m=∑ i ∈ range m, centered (f a i) (f b i) d := by
    have n : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
    simp only [delta,sub_mul,div_mul_cancel₀ _ n,centered,sum_sub_distrib,
      ← sum_filter,sum_const,nsmul_eq_mul,card_range,mul_one]
    ring
  rw [r,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have v (i : ℕ) (_ : i∈range m) :
      |centered (f a i) (f b i) d-centered (raw6 e I ι x a i) (raw6 e I ι x b i) d| ≤ if i∈S then 1 else 0 := by
    by_cases h : i∈S
    · rw [if_pos h]
      simp only [centered]
      split_ifs <;> norm_num
    rw [if_neg h]
    simp only [S,mem_union,not_or] at h
    simp [raw6,table,f,output,state,h.1,h.2]
  apply (sum_le_sum v).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card (show (range m).filter (· ∈ S) ⊆ S from fun i hi => (mem_filter.mp hi).2)).trans c

theorem joint [Fintype K] {s C : ℝ} (hs : s^2=q) (ct : 0≤C)
    (test : (100*C)^4*(q:ℝ)^2≤(m:ℝ)^3) (big : 10^10≤m) (lo : 10*m≤q)
    (sm : t^4≤m) (len : t≤m) (eq : A=q+5) (size : q%6=1)
    (nz : ∀ i ∈ range m,x i≠0) (inj : Set.InjOn (fun i => x i ^ e) (range m))
    (analytic : ∀ a b : Seed q A t,a≠b → ∀ d<6,
      |∑ i ∈ range m,centered (raw6 e I ι x a i) (raw6 e I ι x b i) d|≤(m:ℝ)/q^2+C*t*s) :
    (∀ J : Finset ℕ,J⊆range m → J.card≤t → ∀ y : ℕ → ℕ,(∀ i ∈ J,y i<6) →
      (univ.filter (fun j => ∀ i ∈ J,table e I ι x m ((num q A t).symm j) i=y i)).card*6^J.card=(q*A)^t) ∧
    (∀ a b : Seed q A t,a≠b → ∀ d<6,|delta m (table e I ι x m a) (table e I ι x m b) d-1/6|<11/1000) ∧
    Function.Injective (fun a : Seed q A t => fun i : Fin m => table e I ι x m a i.val) := by
  constructor
  · intro J sub small y hy
    exact rows e I ι x _ nz inj (buckets ι size eq) (by omega) eq len sub small y hy
  have hm : 1≤m := by omega
  have h (a b : Seed q A t) (ne : a≠b) (d : ℕ) (hd : d<6) :
      |delta m (table e I ι x m a) (table e I ι x m b) d-1/6|<11/1000 := by
    have hlim := limit (m:=m) (t:=t) hs (by exact_mod_cast big)
      (by exact_mod_cast (show m≤q by omega)) ct (by positivity) (by exact_mod_cast sm) test
    have v := exceptional e I ι x a b hm d
    have r := analytic a b ne d hd
    have p : 0<(m:ℝ) := by exact_mod_cast hm
    apply lt_of_mul_lt_mul_right _ p.le
    rw [← abs_of_pos p, ← abs_mul, abs_of_pos p]
    rw [abs_lt]
    rcases abs_le.mp v with ⟨v₁,v₂⟩
    rcases abs_le.mp r with ⟨r₁,r₂⟩
    constructor <;> linarith
  refine ⟨h,?_⟩
  intro a b he
  by_contra ne
  have v := h a b ne 0 (by decide)
  rw [identity m hm _ _ (fun i hi => congrFun he ⟨i,hi⟩)] at v
  norm_num at v
end
end Rt124
