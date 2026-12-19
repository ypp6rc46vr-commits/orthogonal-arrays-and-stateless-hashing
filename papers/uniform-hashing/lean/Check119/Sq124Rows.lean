import Check119.Sq124Bucket
import Check119.Single124Projection
namespace Sq124
open Finset StocLaw119
open Single124 (Seed num)
variable {Q n b c A m t : ℕ} [NeZero A]

def output (m n b : ℕ) (Y : Seed Q A t → ℕ → ℕ) (a : Seed Q A t) (i : ℕ) :=
  ((state m b a.1 i).map (color n b)).getD (splitAt Q n (Y a i))

def Uniform (Y : Seed Q A t → ℕ → ℕ) (J : Finset ℕ) :=
  ∀ u : Fin t → Fin A, ∀ f : ℕ → ℕ → ℚ,
    avg Q t (fun p => ∏ i ∈ J, f i (Y (u,p) i)) =
    ∏ i ∈ J, (∑ v ∈ range Q,f i v)/(Q:ℚ)

theorem projection (Y : Seed Q A t → ℕ → ℕ)
    (hq0 : 0<Q) (hn0 : 0<n) (ha : m*b≤A) (eq : A=Q+b) (hc : A=n*c)
    {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t) (law : Uniform Y J)
    (y : ℕ → ℕ) (hy : ∀ i ∈ J,y i<n) :
    avg A t (fun u => avg Q t (fun p =>
      if ∀ i ∈ J,output m n b Y (u,p) i=y i then (1:ℚ) else 0))=(1/(n:ℚ))^J.card := by
  have hq : (Q:ℚ)≠0 := by exact_mod_cast hq0.ne'
  have hn : (n:ℚ)≠0 := by exact_mod_cast hn0.ne'
  have hA : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  let f := fun (i : ℕ) (o : Option ℕ) (v : ℕ) =>
    if (o.map (color n b)).getD (splitAt Q n v)=y i then (1:ℚ) else 0
  let g := fun i o => if i ∈ J then (∑ v ∈ range Q,f i o v)/(Q:ℚ) else 1
  have off : ∀ i ∈ range m,i ∉ J → ∀ o,g i o=1 := by
    intro i _ h o; simp [g,h]
  have fix (u : Fin t → Fin A) :
      avg Q t (fun p => if ∀ i ∈ J,output m n b Y (u,p) i=y i then (1:ℚ) else 0) =
        ∏ i ∈ range m,g i (state m b u i) := by
    rw [← prod_subset sub (f:=fun i => g i (state m b u i)) (fun i hi o => off i hi o _)]
    have z := law u (fun i => f i (state m b u i))
    simp only [f,prod_boole] at z
    refine z.trans ?_
    apply prod_congr rfl
    intro i hi
    simp [g,f,hi]
  simp_rw [fix]
  rw [scan ha sub small g off,← prod_const]
  apply prod_congr rfl
  intro i hi
  have gc (r : ℕ) : g i (some r)=if color n b r=y i then 1 else 0 := by
    simp [g,hi,f]
    split <;> simp [*,div_self hq]
  have gn : g i none=(∑ v ∈ range Q,if splitAt Q n v=y i then (1:ℚ) else 0)/(Q:ℚ) := by simp [g,f,hi]
  simp_rw [gc,gn]
  have a : 1-b/(A:ℚ)=(Q:ℚ)/A := by
    have v : (A:ℚ)=Q+b := by exact_mod_cast eq
    field_simp;linarith
  rw [a]
  have h := bucket hn0 hq0 (eq.symm.trans hc) _ (hy i hi)
  have h' : (A:ℚ)=n*c := by exact_mod_cast hc
  field_simp
  nlinarith only [congrArg (fun x : ℚ => n*x) h,h']

theorem rows (Y : Seed Q A t → ℕ → ℕ)
    (hq0 : 0<Q) (hn0 : 0<n) (ha : m*b≤A) (eq : A=Q+b) (hc : A=n*c)
    {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t) (law : Uniform Y J)
    (y : ℕ → ℕ) (hy : ∀ i ∈ J,y i<n) :
    (univ.filter (fun i : Fin ((Q*A)^t) =>
      ∀ j ∈ J,output m n b Y ((num Q A t).symm i) j=y j)).card * n^J.card=(Q*A)^t := by
  let e := (num Q A t).symm
  let U := univ.filter (fun i => ∀ j ∈ J,output m n b Y (e i) j=y j)
  have h := projection Y hq0 hn0 ha eq hc sub small law y hy
  let f := fun a : Seed Q A t => if ∀ j ∈ J,output m n b Y a j=y j then (1:ℚ) else 0
  have g : (∑ u,∑ p,f (u,p))=(U.card:ℚ) := by
    rw [← Fintype.sum_prod_type f,← Equiv.sum_comp e f]
    unfold f
    rw [← sum_filter]
    simp [U]
  change (∑ u,(∑ p,f (u,p))/(Q:ℚ)^t)/(A:ℚ)^t = _ at h
  rw [← sum_div,g,div_pow,one_pow] at h
  have hn : (Q:ℚ)≠0 := by exact_mod_cast hq0.ne'
  have an : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  have hn' : (n:ℚ)≠0 := by exact_mod_cast hn0.ne'
  have v : (U.card:ℚ)*(n:ℚ)^J.card=((Q:ℚ)*A)^t := by
    rw [mul_pow (Q:ℚ) (A:ℚ)]
    field_simp at h
    linarith
  change U.card*n^J.card=_
  exact_mod_cast v
end Sq124
