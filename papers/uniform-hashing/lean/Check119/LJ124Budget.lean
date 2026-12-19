import Check119.LinearCost
namespace LJ124
open LinearCoin119 LinearRepair119 Finset
variable {m n t b Q : ℕ}

theorem scale (ht : 1≤t) (hn : 2≤n) (h : 4*t<m) (big : (5*(n*t+m))^4 < m*t^4) :
    30^4<m ∧ 135000<t ∧ m≤t^2 := by
  have i : 30*t≤5*(n*t+m) := by nlinarith
  have u := (Nat.pow_le_pow_left i 4).trans_lt big
  rw [mul_pow] at u
  have hm := Nat.lt_of_mul_lt_mul_right u
  have s := (Nat.pow_le_pow_left (show 5*m ≤ 5*(n*t+m) by omega) 4).trans_lt big
  rw [show (5*m)^4=m*(625*m^3) by ring] at s
  have d := Nat.lt_of_mul_lt_mul_left s
  refine ⟨hm,?_,?_⟩
  · by_contra! v
    have z := Nat.pow_le_pow_left v 4
    have l := Nat.mul_le_mul_left 625 (Nat.pow_le_pow_left hm.le 3)
    omega
  by_contra! v
  have e : t^4 ≤ m^2 := by rw [show t^4=(t^2)^2 by ring]; exact Nat.pow_le_pow_left v.le _
  have l : m^2≤m^3 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

noncomputable def P (m : ℕ) : ℕ := 2^(14*Nat.clog 2 m)
noncomputable def eta (m : ℕ) : ℝ := 1/(P m:ℝ)
noncomputable def hit (m H : ℕ) (v : ℝ) : ℝ :=
  (prefixHits (P m) (H/(8*(1+eta m)*v)) (H/(8*v)):ℝ)/(P m:ℝ) +
  (indexHits H v (eta m):ℝ)/(H:ℝ)

theorem one (s : Small m b Q t) (hn : 2≤n) (big : (5*(n*t+m))^4 < m*t^4)
    {k H : ℕ} (hk : k≤4*t) {v : ℝ} (hv : 0<v) (lo : v ≤ w m Q (Q+b) t k)
    (hi : w m Q (Q+b) t k ≤ (1+eta m)*v) (l : 4*v<H) (u : (H:ℝ)≤8*v) :
    2*w m Q (Q+b) t k ≤ H ∧ (H:ℝ) ≤ 8*w m Q (Q+b) t k ∧
    (m:ℝ)^10*hit m H v ≤ 6/(m:ℝ)^4 := by
  obtain ⟨_,a,r⟩ := scale s.strength hn s.large big
  have t0 : 2^(10+4) ≤ t := by omega
  have p : 0<P m := by unfold P; positivity
  have e : eta m=1/2^((10+4)*Nat.clog 2 m) := by simp [eta,P]
  have pp : 0<eta m := by unfold eta;positivity
  have small : eta m ≤ 1 := by rw [e];exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  rw [e] at hi
  obtain ⟨hw,h8,_,_,_,width⟩ := fine s hk r t0 hv lo hi l u
  rw [← e] at width
  have ord : (H:ℝ)/(8*(1+eta m)*v) ≤ H/(8*v) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hx : (prefixHits (P m) (H/(8*(1+eta m)*v)) (H/(8*v)):ℝ) ≤ 3 := by
    have h := prefixCost (P:=P m) ord (by
      apply le_trans (mul_le_mul_of_nonneg_left width (Nat.cast_nonneg (P m)))
      unfold eta
      field_simp
      exact le_rfl)
    unfold prefixHits
    exact_mod_cast h
  have hj : (indexHits H v (eta m):ℝ) ≤ H*(eta m+eta m)+1 := labelCost hv pp.le pp.le small l
  refine ⟨hw,h8,?_⟩
  have z := bill s hk r t0 hw hx (hj.trans (by rw [e]))
  simpa only [hit,P,Nat.cast_pow,Nat.cast_ofNat] using z

theorem mixture {I : Type} [Fintype I] (s : Small m b Q t) (hn : 2≤n)
    (big : (5*(n*t+m))^4 < m*t^4) (k H : I → ℕ) (v μ : I → ℝ)
    (hk : ∀ i,k i≤4*t) (hv : ∀ i,0<v i) (lo : ∀ i,v i ≤ w m Q (Q+b) t (k i))
    (hi : ∀ i,w m Q (Q+b) t (k i) ≤ (1+eta m)*v i)
    (l : ∀ i,4*v i<H i) (u : ∀ i,(H i:ℝ)≤8*v i)
    (prob : ∀ i,0≤μ i) (sub : ∑ i,μ i≤1)
    (K G : ℝ) (pos : 0≤K) :
    (∑' j : ℕ, (7/8:ℝ)^j * (G + ∑ i, μ i * (K * ((m:ℝ)^10*hit m (H i) (v i)))))
      ≤ 8*G + 48*K/(m:ℝ)^4 := by
  have z := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (one s hn big (hk i) (hv i) (lo i) (hi i) (l i) (u i)).2.2 pos) (prob i)
  rw [← sum_mul] at z
  have e := z.trans (mul_le_of_le_one_left (by positivity) sub)
  rw [restart]
  have f : 48*K/(m:ℝ)^4=8*(K*(6/(m:ℝ)^4)) := by ring
  rw [f]
  linarith

theorem joint (s : Small m b Q t) (hn : 2≤n) (big : (5*(n*t+m))^4 < m*t^4)
    (H : ℕ → ℕ) (v : ℕ → ℝ) (hv : ∀ i ≤ 4*t,0<v i)
    (lo : ∀ i ≤ 4*t,v i ≤ w m Q (Q+b) t i)
    (hi : ∀ i ≤ 4*t,w m Q (Q+b) t i ≤ (1+eta m)*v i)
    (l : ∀ i ≤ 4*t,4*v i<H i) (u : ∀ i ≤ 4*t,(H i:ℝ)≤8*v i)
    (μ : Fin (4*t+1) → ℝ) (prob : ∀ i,0≤μ i) (sub : ∑ i,μ i≤1) :
    let label := chance (m:=m) (b:=b) (Q:=Q) (t:=t) (fun i => H i)
    (∑ x,label x)=1/8 ∧
    (∀ x,(x.2.2.2.val:ℝ)<H x.1.val ∧
      ∑' j : ℕ, (7/8:ℝ)^j*label x=1/((Q+b:ℕ):ℝ)^(16*t)) ∧
    ∀ K G : ℝ,0≤K →
    (∑' j : ℕ, (7/8:ℝ)^j * (G + ∑ i, μ i * (K * ((m:ℝ)^10*hit m (H i.val) (v i.val)))))
      ≤ 8*G + 48*K/(m:ℝ)^4 := by
  have e := accepted s (fun i => H i) (fun i p => by
    have h := one s hn big p (hv i p) (lo i p) (hi i p) (l i p) (u i p)
    exact ⟨h.1,h.2.1⟩)
  refine ⟨e.1,e.2,?_⟩
  exact mixture s hn big Fin.val (fun i => H i.val) (fun i => v i.val) μ
    (fun i => Nat.le_of_lt_succ i.isLt) (fun i => hv _ (Nat.le_of_lt_succ i.isLt))
    (fun i => lo _ (Nat.le_of_lt_succ i.isLt)) (fun i => hi _ (Nat.le_of_lt_succ i.isLt))
    (fun i => l _ (Nat.le_of_lt_succ i.isLt)) (fun i => u _ (Nat.le_of_lt_succ i.isLt)) prob sub
end LJ124
