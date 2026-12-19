import Check119.Single124Error
import Check119.Single124Bucket
namespace Single124
open Finset Polynomial StocLaw119 StocPeak119
noncomputable section
variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {q A t m l d : ℕ} [NeZero A]

def block (G : ℕ → ℝ) (w : ℕ) (B : ℝ) :=
  ∀ i : ℕ, |prefixSum G ((i+1)*w)-prefixSum G (i*w)| ≤ B

def Mixed (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (f : K →+* L) (t l : ℕ) (s : ℝ) (A : ℕ) :=
  ∀ a b : Seed q A t,
    let W := ((poly ι a).map f)*((poly ι b).map f)^5
    (∃ r : L,W.eval r=0 ∧ (derivative W).eval r≠0) →
    W.roots.toFinset.card≤42*t → ∀ c<6,∀ j≤3,block (score ι x ell a b c) (7^j*l) (35*t*s)

theorem scanCost (m : ℕ) (z : Fin t → Fin A) :
    (linear (labels 5 z) m t).1=stop m 5 z ∧
    (linear (labels 5 z) m t).2≤2*(t+1) := linear_spec _ _ _

theorem rangeOut (m : ℕ) (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ)
    (low : ∀ v,ell v<6) (a : Seed q A t) (i : ℕ) : output m ι x ell a i<6 := by
  unfold output state
  split
  next h => exact Nat.lt_succ_of_le ((valid m a.1).2.2 i h).2
  exact low _

theorem identity (m : ℕ) (hm : 1≤m) (u v : ℕ → ℕ)
    (e : ∀ i<m,u i=v i) : delta m u v 0=1 := by
  have h : (range m).filter (fun i => (u i+6-v i)%6=0)=range m := by
    apply filter_true_of_mem
    intro i hi
    rw [e i (mem_range.mp hi)]
    omega
  rw [delta,h,card_range,div_self]
  exact_mod_cast (by omega : m≠0)

set_option maxHeartbeats 1000000 in
theorem joint [Fintype K] [CharP K 7] [ExpChar K 7]
    (ι : Fin q ≃ K) (x : ℕ → K) (ell : K → ℕ) (f : K →+* L)
    (ht : 1≤t) (len : t≤m) (lo : 10*m≤q) (hi : q≤70*m)
    (eq : A=q+5) (size : q=6*d+1) (grid : q=2401*l) (odd : l%2=1)
    {s : ℝ} (ps : 0≤s) (hs : s^2=q) (small : (100000*(t:ℝ))^2≤m)
    (inj : Set.InjOn x (range m)) (low : ∀ v,ell v<6) (zero : ell 0=0)
    (power : ∀ v : K,v≠0 → (3:K)^ell v=v^d)
    (sp : ∀ a : Seed q A t,((poly ι a).map f).Splits (RingHom.id L))
    (mix : Mixed ι x ell f t l s A) :
    let F := fun i => output m ι x ell ((num q A t).symm i)
    (∀ i j,F i j<6) ∧
    (∀ J : Finset ℕ,J ⊆ range m → J.card≤t → ∀ y : ℕ → ℕ,(∀ i ∈ J,y i<6) →
      (univ.filter (fun a => ∀ i ∈ J,F a i=y i)).card * 6^J.card=(q*A)^t) ∧
    Function.Injective (fun a (i : Fin m) => F a i.val) ∧
    (∀ a b,a≠b → ∀ c<6,|delta m (F a) (F b) c-1/6|<45/1000 ∧ delta m (F a) (F b) c<1/4) := by
  intro F
  have hm : 1≤m := by omega
  have cap : A≤q*q := by nlinarith
  have bucket := buckets ι ell size eq (by omega) low zero power
  have cst : 10*m≤7^(3+1)*l := by norm_num;omega
  have k : s^2=2401*(l:ℝ) := hs.trans (by exact_mod_cast grid)
  have all (a b : Fin ((q*A)^t)) (ne : a≠b) (c : ℕ) (hc : c<6) :
      |delta m (F a) (F b) c-1/6|<45/1000 ∧ delta m (F a) (F b) c<1/4 := by
    have e := (num q A t).symm.injective.ne ne
    obtain ⟨r,j⟩ := witness ι _ _ cap ht e f (sp _)
    have g := mix _ _ r j c hc
    exact sharp hm (by omega : 2401*l≤70*m) k small
      (full ι x ell _ _ ht hm (by omega) inj c ps odd cst g)
  refine ⟨fun i j => rangeOut m ι x ell low _ j,fun J sub few y hy =>
    rows ι x ell inj bucket (by omega) eq len sub few y hy,?_,all⟩
  intro a b e
  by_contra ne
  have v := identity m hm (F a) (F b) (fun i hi => congrFun e ⟨i,hi⟩)
  have u := (all a b ne 0 (by decide)).2
  rw [v] at u
  norm_num at u
end
end Single124
