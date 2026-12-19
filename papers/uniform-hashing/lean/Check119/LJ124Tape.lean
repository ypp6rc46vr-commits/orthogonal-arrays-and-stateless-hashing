import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
namespace LJ124
open scoped ENNReal
noncomputable section
variable {X Y F S : Type}

def Stops (code : X → List Bool) : Prop :=
  ∀ i j u v,code i ++ u = code j ++ v → i=j

def mass (l : List Bool) : ℝ≥0∞ := (1/2:ℝ≥0∞)^l.length

theorem append (u v : List Bool) : mass (u++v)=mass u*mass v := by
  simp [mass,pow_add]

theorem fresh (code : X → List Bool) (u : X → ℝ≥0∞) (v : List Bool) :
    ∑' x,mass (code x++v)*u x = (∑' x,mass (code x)*u x)*mass v := by
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x;rw [append,mul_right_comm]

theorem comp {code : X → List Bool} (h : Stops code) {Y : X → Type}
    (b : ∀ x,Y x → List Bool) (g : ∀ x,Stops (b x)) :
    Stops (fun z : Sigma Y => code z.1 ++ b z.1 z.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ u v e
  simp only [List.append_assoc] at e
  obtain rfl := h _ _ _ _ e
  obtain rfl := g _ _ _ _ _ (List.append_cancel_left e)
  rfl

def path (a : F ⊕ S → List Bool) : List F → S → List Bool
  | [], s => a (.inr s)
  | f::l, s => a (.inl f) ++ path a l s

theorem terminal {a : F ⊕ S → List Bool} (h : Stops a) :
    Stops (fun z : List F × S => path a z.1 z.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ u v
  induction i generalizing j with
  | nil =>
    cases j with
    | nil =>
      intro e
      have eq := h (.inr s) (.inr t) u v e
      simp [Sum.inr.inj eq]
    | cons f l =>
      simp only [path,List.append_assoc]
      intro e
      cases h _ _ _ _ e
  | cons f l ih =>
    cases j with
    | nil =>
      simp only [path,List.append_assoc]
      intro e
      cases h _ _ _ _ e
    | cons g r =>
      simp only [path,List.append_assoc]
      intro e
      have eq := Sum.inl.inj (h _ _ _ _ e)
      subst g
      have b := ih r (List.append_cancel_left e)
      simp only [Prod.mk.injEq] at b
      simp [b]
end
end LJ124
