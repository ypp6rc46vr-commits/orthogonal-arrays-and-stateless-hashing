import Check119.StocPeak
import Mathlib.Data.Finset.Sort

namespace StocPeak119
open Finset

def Hits (x : ℕ → ℕ) (D S : Finset ℕ) : Prop :=
  (∀ i : Fin S.card, x i.val = S.orderEmbOfFin rfl i) ∧
  (∀ l : Fin (D \ S).card, x (S.card+l.val) = (D \ S).orderEmbOfFin rfl l.rev)

instance (x : ℕ → ℕ) (D S : Finset ℕ) : Decidable (Hits x D S) := by unfold Hits; infer_instance
end StocPeak119
