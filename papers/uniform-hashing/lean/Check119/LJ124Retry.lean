import Check119.LJ124Tape
namespace LJ124
open scoped ENNReal
open Finset
noncomputable section
variable {F S : Type}
abbrev Hist (F : Type) (n : ℕ) := {l : List F // l.length=n}

def addHead (F : Type) (n : ℕ) : (F × Hist F n) ≃ Hist F (n+1) where
  toFun a := ⟨a.1::a.2.val,by simp [a.2.property]⟩
  invFun
    | ⟨[],h⟩ => by simp at h
    | ⟨x::l,h⟩ => (x,⟨l,by simpa using h⟩)
  left_inv := by rintro ⟨x,⟨l,h⟩⟩;rfl
  right_inv := by rintro ⟨_|⟨x,l⟩,h⟩;simp at h;rfl

def layer (g : List F → ℝ≥0∞) (n : ℕ) := ∑' h : Hist F n,g h.val

theorem zero (g : List F → ℝ≥0∞) : layer g 0=g [] := by
  haveI : Unique (Hist F 0) := ⟨⟨⟨[],rfl⟩⟩,fun l => Subtype.ext (List.length_eq_zero_iff.mp l.property)⟩
  exact tsum_eq_single (⟨[],rfl⟩ : Hist F 0) (fun _ h => (h (Subsingleton.elim _ _)).elim)

theorem nextLayer (g : List F → ℝ≥0∞) (n : ℕ) :
    layer g (n+1)=∑' f : F,layer (fun l => g (f::l)) n := by
  unfold layer
  rw [← (addHead F n).tsum_eq]
  exact ENNReal.tsum_prod (f:=fun f (l : Hist F n) => g (f::l.val))

theorem total (g : List F → ℝ≥0∞) : ∑' l,g l = ∑' n,layer g n := by
  rw [← (Equiv.sigmaFiberEquiv (@List.length F)).tsum_eq]
  exact ENNReal.tsum_sigma (fun n (l : Hist F n) => g l.val)

variable (a : F ⊕ S → List Bool)
def reject := ∑' f : F,mass (a (.inl f))
def pay (u : S → ℝ≥0∞) (l : List F) := ∑' s : S,mass (path a l s)*u s
def once (u : S → ℝ≥0∞) := ∑' s : S,mass (a (.inr s))*u s

theorem times (u : S → ℝ≥0∞) (n : ℕ) :
    layer (pay a u) n = reject a ^ n * once a u := by
  induction n with
  | zero => rw [zero,pow_zero,one_mul];rfl
  | succ n ih =>
    rw [nextLayer,pow_succ',mul_assoc,← ih]
    unfold reject layer pay
    simp_rw [path,append,mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

theorem retry (u : S → ℝ≥0∞) :
    ∑' z : List F × S,mass (path a z.1 z.2)*u z.2 = (1-reject a)⁻¹ * once a u := by
  rw [ENNReal.tsum_prod (f:=fun l s => mass (path a l s)*u s)]
  change (∑' l,pay a u l)=_
  rw [total]
  simp_rw [times,ENNReal.tsum_mul_right,ENNReal.tsum_geometric]

theorem terminates (h : reject a + once a (fun _ => 1) = 1) (p : reject a < 1) :
    ∑' z : List F × S,mass (path a z.1 z.2) = 1 := by
  have t := retry a (fun _ => 1)
  have r : reject a ≠ ⊤ := (p.trans ENNReal.one_lt_top).ne
  have e : once a (fun _ => 1)=1-reject a := by
    conv_rhs => lhs;rw [← h]
    exact (ENNReal.add_sub_cancel_left r).symm
  rw [e,ENNReal.inv_mul_cancel (tsub_pos_of_lt p).ne' (by finiteness)] at t
  simpa using t
end
end LJ124
