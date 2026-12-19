import Check119.LJ124Pack
import Check119.CloseFamily
namespace LJ124
open CloseDual119 LinearPrefix119 Finset
variable {n w r g h : ℕ} [NeZero n] {L : Type}

def piece (r i : ℕ) (xs : List Bool) := (xs.drop (i*r)).take r

theorem undigit {xs ys : List Bool} (len : xs.length=ys.length)
    (hx : xs.length≤r) (hr : 2^r≤n) (e : (value xs : ZMod n)=value ys) : xs=ys := by
  have a := congrArg ZMod.val e
  have b : value xs<n := (short _).trans_le ((Nat.pow_le_pow_right (by decide) hx).trans hr)
  have c : value ys<n := (short _).trans_le ((Nat.pow_le_pow_right (by decide) (len ▸ hx : ys.length≤r)).trans hr)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c] at a
  calc
    xs=bits xs.length (value xs) := (back _).symm
    _=ys := by rw [len,a,back]

theorem unpack {xs ys : List Bool} (len : xs.length=ys.length)
    (fit : xs.length≤g*r) (hr : 2^r≤n)
    (e : ∀ i<g,(value (piece r i xs) : ZMod n)=value (piece r i ys)) : xs=ys := by
  induction g generalizing xs ys with
  | zero =>
    simp at fit
    subst xs
    exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | succ g ih =>
    have p := e 0 (by omega)
    simp only [piece,zero_mul,List.drop_zero] at p
    have q := undigit (by simp [len]) (List.length_take_le r xs) hr p
    have d : xs.drop r=ys.drop r := by
      apply ih (by simp [len]) (by rw [List.length_drop];rw [Nat.succ_mul] at fit;omega)
      intro i hi
      simpa [piece,Nat.succ_mul,List.drop_drop,add_comm] using e (i+1) (by omega)
    exact (List.take_append_drop r xs).symm.trans (by rw [q,d,List.take_append_drop])

def digits (A : Pack L w) (g h n : ℕ) (x : L) (i : Fin g × Fin h) : ZMod n :=
  value (piece (Nat.log 2 n) (finProdFinEquiv i).val (A.enc x))

theorem decodeBits (A : Pack L w) (fit : w≤g*h*Nat.log 2 n) :
    Function.Injective (digits A g h n) := by
  intro x y e
  apply A.inj
  apply unpack (by rw [A.size,A.size]) (by rw [A.size];exact fit) (Nat.pow_log_le_self 2 (NeZero.ne n))
  intro i hi
  have d := congrFun e (finProdFinEquiv.symm ⟨i,hi⟩)
  simpa only [digits,Equiv.apply_symm_apply] using d

variable {δ α β S Y : Type} [Fintype δ] [Fintype α] [Fintype β] [DecidableEq δ]
    [DecidableEq α] [DecidableEq β] [Fintype Y] [DecidableEq Y] [Fintype L] {t : ℕ}
theorem family {B : δ → Fin h → ZMod n} (dist : distance B t)
    (A : Pack L w) (fit : w≤g*h*Nat.log 2 n) (tail : L → S)
    (f : α ↪ Fin g × δ) (k : β ↪ Fin g × Fin h) (small : Fintype.card α ≤ t)
    (τ : S → Y) (law : ∀ y, Fintype.card Y *
      (univ.filter (fun l => τ (tail l) = y)).card = Fintype.card L) :
    let R := row (digits A g h n) (transpose (blocks (Fin g) B)) tail
    Function.Injective R ∧ ∀ (x : V n (α ⊕ β)) (y : Y),
      Fintype.card (V n (α ⊕ β) × Y) * (univ.filter (fun p =>
        (readAt f k (R p).1, τ (R p).2) = (x,y))).card =
        Fintype.card (L × V n (Fin g × δ)) :=
  uniform dist _ (decodeBits A fit) tail f k small τ law
end LJ124

namespace LJ124
open CloseDual119 LinearPrefix119 Finset
open scoped ENNReal
variable {n g h w t : ℕ} [NeZero n] {L δ α β S Y F T : Type} [Fintype δ] [Fintype α]
    [Fintype β] [DecidableEq δ] [DecidableEq α] [DecidableEq β] [Fintype Y]
    [DecidableEq Y] [Fintype L] [DecidableEq L] [DecidableEq S]

theorem sameProcess {B : δ → Fin h → ZMod n} (dist : distance B t)
    (A : Pack L w) (fit : w≤g*h*Nat.log 2 n) (tail : L → S)
    (f : α ↪ Fin g × δ) (k : β ↪ Fin g × Fin h) (small : Fintype.card α ≤ t)
    (τ : S → Y) (law : ∀ y, Fintype.card Y *
      (univ.filter (fun l => τ (tail l) = y)).card = Fintype.card L)
    (a : F ⊕ T → List Bool) (out : T → L × V n (Fin g × δ))
    (stop : Stops a) (tot : reject a + once a (fun _ => 1) = 1) (p : reject a < 1)
    (atom : ∀ z, once a (fun s => if out s=z then 1 else 0) =
      (1-reject a)*(Fintype.card (L × V n (Fin g × δ)) : ℝ≥0∞)⁻¹) :
    let R := row (digits A g h n) (transpose (blocks (Fin g) B)) tail
    let W := fun z : List F × T => path a z.1 z.2
    Stops W ∧ (∑' z,mass (W z))=1 ∧ Function.Injective R ∧
    (∀ z,(∑' i : List F × T, if R (out i.2)=R z then mass (W i) else 0) =
      (Fintype.card (L × V n (Fin g × δ)) : ℝ≥0∞)⁻¹) ∧
    (∀ (x : V n (α ⊕ β)) (y : Y),
      Fintype.card (V n (α ⊕ β) × Y) * (univ.filter (fun q =>
        (readAt f k (R q).1, τ (R q).2) = (x,y))).card =
        Fintype.card (L × V n (Fin g × δ))) ∧
    (∀ c : F ⊕ T → ℝ≥0∞, (∑' z : List F × T,mass (W z)*bill c z.1 z.2) ≤
      (1-reject a)⁻¹ * (failed a c + once a (fun s => c (.inr s)))) := by
  intro R W
  obtain ⟨inj,bal⟩ := family dist A fit tail f k small τ law
  refine ⟨terminal stop,terminates a tot p,inj,?_,bal,fun c => work a c tot p⟩
  intro z
  have eq : Function.Injective R := inj
  simp_rw [eq.eq_iff]
  exact acceptedLabel a out z p _ (atom z)
end LJ124
