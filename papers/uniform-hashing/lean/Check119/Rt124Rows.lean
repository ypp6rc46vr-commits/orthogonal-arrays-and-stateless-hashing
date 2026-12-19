import Check119.Rt124Field
namespace Rt124
open Finset StocLaw119
open Single124 (Seed num Bucket scan state)
variable {K : Type} [Field K] [Fintype K] {q m A t R : ℕ} [NeZero A] [NeZero R]
variable (e : ℕ) (I : Fin R ↪ K)

def output (m : ℕ) (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (a : Seed q A t) (i : ℕ) := (state m a.1 i).getD (ell (T e I ι a.1 a.2 (x i)))

theorem projection (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (nz : ∀ i ∈ range m,x i≠0) (inj : Set.InjOn (fun i => x i ^ e) (range m)) (bucket : Bucket ell A) (ha : m*5≤A) (eq : A=q+5)
    (len : t≤m) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t)
    (y : ℕ → ℕ) (hy : ∀ i ∈ J,y i<6) :
    avg A t (fun u => avg q t (fun p =>
      if ∀ i ∈ J,output e I m ι x ell (u,p) i=y i then (1:ℚ) else 0))=(1/6:ℚ)^J.card := by
  have hq : (q:ℚ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt (ι.symm 0).isLt).ne'
  have hA : (A:ℚ)≠0 := by exact_mod_cast NeZero.ne A
  let f := fun (i : ℕ) (o : Option ℕ) (v : K) =>
    if o.getD (ell v)=y i then (1:ℚ) else 0
  let g := fun i o => if i ∈ J then (∑ v : K,f i o v)/(q:ℚ) else 1
  have off : ∀ i ∈ range m,i ∉ J → ∀ o,g i o=1 := by
    intro i _ h o; simp [g,h]
  have fix (u : Fin t → Fin A) :
      avg q t (fun p => if ∀ i ∈ J,output e I m ι x ell (u,p) i=y i then (1:ℚ) else 0) =
        ∏ i ∈ range m,g i (state m u i) := by
    rw [← prod_subset sub (f:=fun i => g i (state m u i)) (fun i hi o => off i hi o _)]
    have z := conditional e I ι u x sub small len nz inj (fun i => f i (state m u i))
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

theorem rows (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (nz : ∀ i ∈ range m,x i≠0) (inj : Set.InjOn (fun i => x i ^ e) (range m)) (bucket : Bucket ell A) (ha : m*5≤A) (eq : A=q+5)
    (len : t≤m) {J : Finset ℕ} (sub : J ⊆ range m) (small : J.card≤t)
    (y : ℕ → ℕ) (hy : ∀ i ∈ J,y i<6) :
    (univ.filter (fun i : Fin ((q*A)^t) =>
      ∀ j ∈ J,output e I m ι x ell ((num q A t).symm i) j=y j)).card * 6^J.card=(q*A)^t := by
  let enc := (num q A t).symm
  let U := univ.filter (fun i => ∀ j ∈ J,output e I m ι x ell (enc i) j=y j)
  have h := projection e I ι x ell nz inj bucket ha eq len sub small y hy
  let f := fun a : Seed q A t => if ∀ j ∈ J,output e I m ι x ell a j=y j then (1:ℚ) else 0
  have g : (∑ u,∑ p,f (u,p))=(U.card:ℚ) := by
    rw [← Fintype.sum_prod_type f,← Equiv.sum_comp enc f]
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
end Rt124
