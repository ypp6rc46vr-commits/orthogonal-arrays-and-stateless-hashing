import Check119.LJ124Rows
import Check119.LinearAccept
namespace LJ124
open LinearCoin119 LinearRepair119 Finset
variable {m b Q t u : ℕ}
noncomputable section
def bin (hu : 0<u) (cap : m≤t*u) (x : Fin m) : Fin t :=
  ⟨x.val/u,(Nat.div_lt_iff_lt_mul hu).mpr (x.isLt.trans_le cap)⟩

def slot (hu : 0<u) (x : Fin m) : Fin u := ⟨x.val%u,Nat.mod_lt _ hu⟩

def group (hu : 0<u) (cap : m≤t*u) (S : Finset (Fin m)) (c : ↥S → Fin b) (i : Fin t) :=
  (((S.attach.filter (fun x => bin hu cap x.val=i)).sort (· ≤ ·))).map
    (fun x => (slot hu x.val,c x))

theorem grouped (hu : 0<u) (cap : m≤t*u) (S : Finset (Fin m)) (c : ↥S → Fin b) (x : Fin m) (y : Fin b) :
    (slot hu x,y) ∈ group hu cap S c (bin hu cap x) ↔ ∃ h : x∈S,c ⟨x,h⟩=y := by
  simp only [group,List.mem_map,mem_sort,mem_filter,mem_attach,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z,h⟩,e,f,g⟩
    have a : z.val/u=x.val/u := congrArg Fin.val e
    have d : z.val%u=x.val%u := congrArg Fin.val f
    have l : z=x := Fin.ext (by rw [← Nat.mod_add_div z.val u,d,a,Nat.mod_add_div])
    subst z
    exact ⟨h,g⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨x,h⟩,rfl,rfl,rfl⟩

theorem occupied (hu : 0<u) (cap : m≤t*u) (S : Finset (Fin m)) (c : ↥S → Fin b) :
    (List.ofFn (group hu cap S c)).flatten.length=S.card := by
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,group,List.length_map,length_sort]
  exact (card_eq_sum_card_fiberwise (s:=S.attach) (t:=univ) (f:=fun x => bin hu cap x.val)
    (fun _ _ => mem_univ _)).symm.trans card_attach

def bucket (hu : 0<u) (cap : m≤t*u) (x : Labels m b Q t) : Rows (Fin u × Fin b) t :=
  ⟨List.ofFn (group hu cap x.2.1.val x.2.2.1),List.length_ofFn,by
    rw [occupied,(mem_powersetCard.mp x.2.1.property).2,card_empty,Nat.sub_zero]
    exact (valid x).1⟩

theorem copy (s : Small m b Q t) (x : Labels m b Q t) :
    x.2.2.2.val<2^(16*t*Nat.clog 2 (Q+b)+3) := by
  let c := if (∅ : Finset (Fin m)).card ≤ x.1.val then (weights m b Q t x.1.val).toNat else 0
  let f : Fin c → Labels m b Q t := fun j => ⟨x.1,x.2.1,x.2.2.1,j⟩
  have inj : Function.Injective f := by
    intro j k e
    exact Fin.ext (congrArg (fun z : Labels m b Q t => z.2.2.2.val) e)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,countAll s] at h
  have e := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (Q+b)) (16*t)
  rw [← pow_mul,mul_comm (Nat.clog _ _)] at e
  exact x.2.2.2.isLt.trans_le (h.trans (e.trans (Nat.pow_le_pow_right (by decide) (by omega))))
end
end LJ124
