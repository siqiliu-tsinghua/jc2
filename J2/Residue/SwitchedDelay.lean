module

public import J2.Residue.ChildDelay
public import J2.Residue.ReadZoom
public import J2.Residue.CarryPowers

/-! # Delays of switched weighted powers through shifts and splits -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V G H : Plane K}
    {r s D c k a b d e p i j l m n N M : ℕ} {v : K}

/-- A polynomial weight on a switched power follows the whole translation
path. Its border stays fixed. -/
theorem Shifts.switched_weight (path : Shifts r s c k P Q U V)
    (hv : Value Q (G*P^p) m N i v) (hm : 0 < m) :
    ∃ W, border W = border G ∧ Value V (W*U^p) m N i v := by
  induction path with
  | refl => exact ⟨G,rfl,hv⟩
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨W,hw,hv⟩ := ih
    refine ⟨subst (x K) (shiftY a z) W,?_,?_⟩
    · rw [border_subst]
      simp [shiftY,t.ap.ne',hw]
    simpa only [map_mul,map_pow] using hv.shift hm t.ap z

theorem Residue.zoom_at_zero (hh : (border G).eval 0 = 0) (hl : l ≤ a) (hl' : l ≤ b) :
    x K^l ∣ zoom a b G := by
  have hw : Bound (inward a b) G (-↑l) := by
    intro d hd
    rw [wt_inward]
    by_contra! he
    have hx : d 0 = 0 := by
      by_contra! hn
      have := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hn)
      rw [← Nat.cast_mul,← Nat.cast_mul] at he
      omega
    have hy : d 1 = 0 := by
      by_contra! hn
      have := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hn)
      rw [← Nat.cast_mul,← Nat.cast_mul] at he
      omega
    have hd' : d = idx 0 0 := by ext j; fin_cases j <;> simp [hx,hy]
    rw [hd'] at hd
    apply MvPolynomial.mem_support_iff.mp hd
    rw [← border_coeff,coeff_zero_eq_eval_zero,hh]
  rw [zoom_eq hw]
  exact dvd_mul_right _ _

theorem Residue.Value.power_child (hv : Value Q (G*P^p) m N i v) (hn : v ≠ 0)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*n)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*m)))
    (hg : x K^l ∣ zoom a b G) (ht : a*m+(l+a*n*p+M) ≤ b*N) :
    ∃ j W, j+(l+a*n*p) = b*i+a*(m-1) ∧
      AtIndex (focus a b m Q) (W*(focus a b n P)^p) m M j v := by
  obtain ⟨W,hw⟩ := hg
  have he : zoom a b (G*P^p) = x K^(l+a*n*p)*(W*(focus a b n P)^p) := by
    rw [← Nat.cast_mul] at hp
    rw [map_mul,map_pow,hw,zoom_eq hp,mul_pow,← pow_mul,pow_add,focus,
      ← Nat.cast_mul,mul_mul_mul_comm]
  have hi := hv.zoom_min hn hm ha hb hq
    (show x K^(l+a*n*p) ∣ _ from ⟨_,he⟩) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' hi
  exact ⟨j,W,hj.symm,hv.zoom_to hm ha hb hq he hj.symm ht⟩

theorem Chart.switched_early [CharZero K] [IsAlgClosed K] (h : Chart P Q r s D c k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hv : Value Q (G*P^p) (s*k) N i v)
    (hi : b*i+a*(s*k-1) < a*(r*k)*p) (ht : a*(s*k)+a*(r*k)*p ≤ b*N) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced hs hc he
  have hm := Nat.mul_pos (h.rp.trans h.right) h.kp
  obtain ⟨_,_,hw⟩ := path.switched_weight hv hm
  by_contra hn
  obtain ⟨j,W,hj,_⟩ := hw.power_child hn hm t.ap t.bp t.first t.second (l := 0)
    (by simp) (M := 0) (by omega)
  omega

theorem Chart.switched_split [CharZero K] [IsAlgClosed K] (h : Chart P Q r s D c k)
    (t : Tie P Q r s k a b) (u : Cut r s D c k a b d e) (s₀ : Split P Q H r s k a b)
    (hv : AtIndex (focus a b (s*k) Q) (G*(focus a b (r*k) P)^p) (s*k) N i v)
    (hi : i < N)
    (hs : ∀ z : K, ∀ m : ℕ, 0 < m → (col H).rootMultiplicity z = m →
      d < e*m ∧ ∃ a b : ℕ,
        Sieve.children r s d e m (Sieve.survives r s m) = false ∧
        a.Coprime b ∧ b*((r+s)*d-e) = a*((r+s)*m-1) ∧
        b*i+a*(s*m-1) < a*(r*m)*p ∧ a*(s*m)+a*(r*m)*p ≤ b*N) : v = 0 := by
  obtain ⟨B,R,hB,rfl⟩ := hv
  by_contra hx
  obtain ⟨z,l,U,W,hl,_,he,hU,hW,hw⟩ :=
    hB.pole (Nat.mul_pos (h.rp.trans h.right) h.kp) hi hx
  obtain ⟨_,β,_,hβ,_,hf⟩ := s₀.powers
  have hh := s₀.col_ne t.bp
  rw [focus,t.second.border_reindex] at he
  change (col (front _ _ _ _)).rootMultiplicity z = _ at he
  rw [hf,map_mul,col_C,map_pow,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hβ) (pow_ne_zero s hh)),
    rootMultiplicity_C,zero_add,order_pow hh] at he
  subst l
  obtain ⟨hd,A,B,h₁,h₂,h₃,h₄,h₅⟩ := hs z _ (Nat.pos_of_mul_pos_left hl) rfl
  have hc : Chart (center z (focus a b (r*k) P)) (center z (focus a b (s*k) Q))
      r s d e (col H |>.rootMultiplicity z) := h.child t u s₀ z rfl hd
  rw [map_mul,map_pow] at hU
  exact hw (hc.switched_early h₁ h₂ h₃ ⟨_,_,hU,hW,rfl⟩ h₄ h₅)

end J2
