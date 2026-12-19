import Mathlib.Algebra.BigOperators.Field
import Check119.Single124Scan
import Check119.Single124Field
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.BigOperators.Fin
namespace Single124
open Finset StocLaw119
variable {K : Type} [Field K] [Fintype K] {q m A t : ℕ} [NeZero A]

abbrev Seed (q A t : ℕ) := (Fin t → Fin A) × (Fin t → Fin q)

def num (q A t : ℕ) : Seed q A t ≃ Fin ((q*A)^t) :=
  ((Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [mul_pow,mul_comm]))

theorem number (a : Seed q A t) :
    (num q A t a).val=(∑ j : Fin t,(a.2 j).val*q^j.val)+q^t*(∑ j : Fin t,(a.1 j).val*A^j.val) := rfl

def output (m : ℕ) (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (a : Seed q A t) (i : ℕ) := (state m a.1 i).getD (ell (T ι a.1 a.2 (x i)))

def Bucket (ell : K → ℕ) (A : ℕ) : Prop :=
  ∀ y : ℕ,y<6 → (∑ v : K,if ell v=y then (1:ℚ) else 0) +
      (∑ c ∈ range 5,if 1+c=y then (1:ℚ) else 0) = A/6

theorem projection [ExpChar K 7] (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (inj : Set.InjOn x (range m)) (bucket : Bucket ell A) (ha : m*5≤A) (eq : A=q+5)
    (len : t≤m) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t)
    (y : ℕ → ℕ) (hy : ∀ i ∈ J,y i<6) :
    avg A t (fun u => avg q t (fun p =>
      if ∀ i ∈ J,output m ι x ell (u,p) i=y i then (1:ℚ) else 0))=(1/6:ℚ)^J.card := by
  have hq : (q:ℚ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt (ι.symm 0).isLt).ne'
  have hA : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  have ix : Set.InjOn (fun i => x i^7) (range m) := fun _ hi _ hj e =>
    inj hi hj (frobenius_inj K 7 e)
  let f := fun (i : ℕ) (o : Option ℕ) (v : K) =>
    if o.getD (ell v)=y i then (1:ℚ) else 0
  let g := fun i o => if i ∈ J then (∑ v : K,f i o v)/(q:ℚ) else 1
  have off : ∀ i ∈ range m,i ∉ J → ∀ o,g i o=1 := by
    intro i _ h o; simp [g,h]
  have fix (u : Fin t → Fin A) :
      avg q t (fun p => if ∀ i ∈ J,output m ι x ell (u,p) i=y i then (1:ℚ) else 0) =
        ∏ i ∈ range m,g i (state m u i) := by
    rw [← prod_subset sub (f:=fun i => g i (state m u i)) (fun i hi o => off i hi o _)]
    have z := conditional ι u x sub small len ix (fun i => f i (state m u i))
    simp only [f,prod_boole] at z
    refine z.trans ?_
    apply prod_congr rfl
    intro i hi
    simp [g,f,hi]
  simp_rw [fix]
  rw [scan ha sub small g off,← prod_const]
  apply prod_congr rfl
  intro i hi
  have gc (c : ℕ) : g i (some (1+c))=if 1+c=y i then 1 else 0 := by
    simp [g,hi,f]
    split <;> simp [*]
    rw [← Fintype.card_congr ι,Fintype.card_fin,div_self hq]
  have gn : g i none=(∑ v : K,if ell v=y i then (1:ℚ) else 0)/(q:ℚ) := by simp [g,f,hi]
  simp_rw [gc,gn]
  have a : 1-5/(A:ℚ)=(q:ℚ)/A := by
    have v : (A:ℚ)=q+5 := by exact_mod_cast eq
    field_simp;linarith
  rw [a]
  field_simp
  linarith [bucket _ (hy i hi)]

theorem rows [ExpChar K 7] (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (inj : Set.InjOn x (range m)) (bucket : Bucket ell A) (ha : m*5≤A) (eq : A=q+5)
    (len : t≤m) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t)
    (y : ℕ → ℕ) (hy : ∀ i ∈ J,y i<6) :
    (univ.filter (fun i : Fin ((q*A)^t) =>
      ∀ j ∈ J,output m ι x ell ((num q A t).symm i) j=y j)).card * 6^J.card=(q*A)^t := by
  let e := (num q A t).symm
  let U := univ.filter (fun i => ∀ j ∈ J,output m ι x ell (e i) j=y j)
  have h := projection ι x ell inj bucket ha eq len sub small y hy
  let f := fun a : Seed q A t => if ∀ j ∈ J,output m ι x ell a j=y j then (1:ℚ) else 0
  have g : (∑ u,∑ p,f (u,p))=(U.card:ℚ) := by
    rw [← Fintype.sum_prod_type f,← Equiv.sum_comp e f]
    unfold f
    rw [← sum_filter]
    simp [U]
  change (∑ u,(∑ p,f (u,p))/(q:ℚ)^t)/(A:ℚ)^t = _ at h
  rw [← sum_div,g,div_pow,one_pow] at h
  have hn : (q:ℚ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt (ι.symm 0).isLt).ne'
  have an : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  have v : (U.card:ℚ)*6^J.card=((q:ℚ)*A)^t := by
    rw [mul_pow (q:ℚ) (A:ℚ)]
    field_simp at h
    linarith
  change U.card*6^J.card=_
  exact_mod_cast v
end Single124
