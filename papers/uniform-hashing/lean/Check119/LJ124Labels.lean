import Check119.LJ124Buckets
namespace LJ124
open LinearCoin119 LinearRepair119 Finset
variable {m b Q t u : ℕ}
noncomputable section

theorem same (hu : 0<u) (cap : m≤t*u) (x y : Labels m b Q t)
    (h : bucket hu cap x=bucket hu cap y) (j : x.2.2.2.val=y.2.2.2.val) : x=y := by
  rcases x with ⟨k,⟨S,hs⟩,c,i⟩
  rcases y with ⟨k',⟨T,ht⟩,d,i'⟩
  have e : group hu cap S c=group hu cap T d := List.ofFn_injective (congrArg Subtype.val h)
  have f (z : Fin m) (a : Fin b) : (∃ p : z∈S,c ⟨z,p⟩=a) ↔ ∃ p : z∈T,d ⟨z,p⟩=a := by
    rw [← grouped hu cap,← grouped hu cap,e]
  have eq : S=T := by
    ext z
    exact ⟨fun p => ((f z _).mp ⟨p,rfl⟩).choose,fun p => ((f z _).mpr ⟨p,rfl⟩).choose⟩
  subst T
  have ke : k=k' := by
    have l := (mem_powersetCard.mp hs).2
    have r := (mem_powersetCard.mp ht).2
    simp only [card_empty,Nat.sub_zero] at l r
    exact Fin.ext (l.symm.trans r)
  subst k'
  have ce : c=d := by
    funext z
    exact ((f z.val (c z)).mp ⟨z.property,rfl⟩).choose_spec.symm
  subst d
  have ie : i=i' := Fin.ext j
  subst i'
  rfl

def labelPack (s : Small m b Q t) (hu : 0<u) (cap : m≤t*u) :
    Pack (Labels m b Q t)
      (5*t+4*t*(Nat.clog 2 u + Nat.clog 2 b)+(16*t*Nat.clog 2 (Q+b)+3)) where
  enc x := (packed ((word u).prod (word b)) t).enc (bucket hu cap x) ++
    bits (16*t*Nat.clog 2 (Q+b)+3) x.2.2.2.val
  size _ := by rw [List.length_append,Pack.size,length]
  inj := by
    intro x y e
    apply same hu cap
    · exact (packed ((word u).prod (word b)) t).inj (List.append_inj_left e (by rw [Pack.size,Pack.size]))
    have a := congrArg value (List.append_inj_right e (by rw [Pack.size,Pack.size]))
    rw [read (copy s x),read (copy s y)] at a
    exact a

def Pack.restrict {X : Type} {w : ℕ} (A : Pack X w) (p : X → Prop) : Pack (Subtype p) w where
  enc x := A.enc x.val
  size x := A.size x.val
  inj _ _ e := Subtype.ext (A.inj e)

def smallPack (r t M : ℕ) (good : (Fin r → Fin 2) × (Fin t → Fin M) → Prop) :=
  (((word 2).vector r).prod ((word M).vector t)).restrict good

def largePack (s : Small m b Q t) (hu : 0<u) (cap : m≤t*u) (k₀ : ℕ) :=
  ((word Q).vector k₀).prod (labelPack s hu cap)

end
end LJ124
