import Check119.Single124Bucket
import Mathlib.FieldTheory.Finite.Basic
namespace Single124
open Finset Polynomial
variable {K : Type} [Field K] [CharP K 7]

theorem powers (K : Type) [Field K] [CharP K 7] :
    Function.Injective (fun j : Fin 6 => (3:K)^j.val) ∧ (3:K)^6=1 := by
  let f := ZMod.castHom (dvd_refl 7) K
  have p : ∀ i j : Fin 6, (3:ZMod 7)^i.val=(3:ZMod 7)^j.val → i=j := by decide
  constructor
  · intro i j e
    apply p
    apply (ZMod.castHom_injective (n:=7) (R:=K))
    simpa using e
  have u : (3:ZMod 7)^6=1 := by decide
  simpa using congrArg f u

theorem symbol [Fintype K] {q d : ℕ} (ι : Fin q ≃ K) (size : q=6*d+1) :
    ∃ ell : K → ℕ, (∀ v,ell v<6) ∧ ell 0=0 ∧
      ∀ v : K,v≠0 → (3:K)^ell v=v^d := by
  classical
  let R := (nthRoots 6 (1:K)).toFinset
  let B := (univ : Finset (Fin 6)).image fun j => (3:K)^j.val
  have z := powers K
  have sub : B ⊆ R := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [show R=(nthRoots 6 (1:K)).toFinset from rfl,Multiset.mem_toFinset,
        mem_nthRoots (by decide : 0<6),← pow_mul,mul_comm,pow_mul,z.2,one_pow]
  have same : B=R := by
    apply eq_of_subset_of_card_le sub
    have a : B.card=6 := by unfold B;rw [card_image_of_injective _ z.1,card_univ,Fintype.card_fin]
    rw [a]
    exact (Multiset.toFinset_card_le (m:=nthRoots 6 (1:K))).trans (card_nthRoots _ _)
  have choices (v : K) : ∃ i : Fin 6,v≠0 → (3:K)^i.val=v^d := by
    by_cases h : v=0
    · exact ⟨0,fun ne => (ne h).elim⟩
    have e : (v^d)^6=1 := by
      rw [← pow_mul,show d*6=Fintype.card K-1 by
        rw [← Fintype.card_congr ι,Fintype.card_fin,size];omega]
      exact FiniteField.pow_card_sub_one_eq_one v h
    have w : v^d ∈ R := Multiset.mem_toFinset.mpr ((mem_nthRoots (by decide : 0<6)).mpr e)
    rw [← same] at w
    obtain ⟨i,_,u⟩ := mem_image.mp w
    exact ⟨i,fun _ => u⟩
  let ell (v : K) := if v=0 then 0 else (choices v).choose.val
  refine ⟨ell,?_,by simp [ell],?_⟩
  · intro v
    unfold ell;split
    · decide
    exact (choices v).choose.isLt
  intro v h
  simpa [ell,h] using (choices v).choose_spec h
end Single124
