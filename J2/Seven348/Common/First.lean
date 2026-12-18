module

public import J2.Seven348.Common.Obstructions

/-! # The possible first splits from the vertical vertex -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}

set_option maxHeartbeats 700000 in
private theorem arithmetic (ha : 0 < a) (hb : 0 < b)
    (hl : b < 6*a) (hh : a < b*3)
    (hr : 0 < k) (hu : 8*k < 48) (hv : 8*(b+k) ≤ 48 ∨ 8*(b*k) ≤ 48)
    (hd : (a:ℤ)*48-b*8 ∣ (b*3-(a:ℤ))*(8*k)) :
    a = 1 ∧ 8*b+8*k = 48 := by
  have ht : ∀ x : Fin 19, ∀ t : Fin 7, ∀ u : Fin 6,
      0 < x.val → 0 < t.val → t.val < 6*x.val → x.val < t.val*3 → 0 < u.val →
      8*(t.val+u.val) ≤ 48 ∨ 8*(t.val*u.val) ≤ 48 →
      (x.val:ℤ)*48-t.val*8 ∣ (t.val*3-(x.val:ℤ))*(8*u.val) →
      x.val = 1 ∧ 8*t.val+8*u.val = 48 := by decide +kernel
  have := Nat.le_mul_of_pos_right b hr
  exact ht ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ha hb hl hh hr hv hd

/-- Every proper first split above the horizontal bound has an integral
reciprocal slope. At the three intermediate slopes its large root is zero. -/
theorem first (h : Pair P Q R f J)
    (hx : 0 < w 0) (hy : 0 < w 1) (hl : w 0 < 6*w 1)
    (hp : Level w P 48) (hn : ¬ ∃ z, PureRow w P 48 z) :
    ∃ b : ℕ, ∃ z : K, 1 ≤ b ∧ b ≤ 5 ∧ w 0 = b*w 1 ∧
      8*b+(faceCol w (48*w 1) P).rootMultiplicity z = 48 ∧
      (1 < b → b < 5 → z = 0) := by
  have ho := (guides h).2
  have ht := top_of_mem hp ho.vertex (by simp [wt_idx])
  have hd := hp.faceCol_degree ho.vertex hx hy
  have hu : w 0*↑(8:ℕ) < ↑(48:ℕ)*w 1 := by omega
  obtain ⟨hl',z,hm,hdiv⟩ := outer_pole (c := 3) h.equation h.jn rfl ho.vertex
    (by decide) (by decide) hx hy hu hp hn
  let D := faceCol w (↑(48:ℕ)*w 1) P
  have hv : D.rootMultiplicity z < 48 := lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd)
    (fun he => hn ⟨_,full_multiplicity (ht.faceCol_ne hx.ne') hd he⟩)
  have h₀ (t : K) : 8 ∣ D.rootMultiplicity t := ho.orders hy hx.ne' hu ht t
  obtain ⟨a,b,d,ha,hb,hδ,hc,hy',hx'⟩ := reduce_pair hy hx
  have hg : Gaps b D := reduced_gaps hc hδ hx' hy'
  obtain ⟨k,hk⟩ := h₀ z
  have hv' : 8*(b+k) ≤ 48 ∨ 8*(b*k) ≤ 48 := by
    by_cases hz : z = 0
    · subst z
      obtain ⟨t,_,ht',hu'⟩ := hg.order_at_zero (ht.faceCol_ne hx.ne') (by rw [hd]; exact hv)
      have hh := Nat.mul_le_mul_left b (Nat.le_of_dvd ht' (h₀ t))
      rw [hd,hk] at hu'
      left; omega
    right
    have hh := hg.order_bound hz
    rw [hd,hk,mul_left_comm] at hh
    exact hh
  have he : (a:ℤ)*48-b*8 ∣ (b*3-(a:ℤ))*(8*k) := by
    change (↑(48:ℕ):ℤ)*w 1-w 0*↑(8:ℕ) ∣ (w 0*↑(3:ℕ)-w 1)*↑(D.rootMultiplicity z) at hdiv
    rw [hk,hx',hy'] at hdiv
    push_cast at hdiv
    apply (mul_dvd_mul_iff_left hδ.ne').mp
    convert hdiv using 1 <;> ring
  have hl'' : b < 6*a := by
    rw [hx',hy',mul_left_comm] at hl
    exact_mod_cast lt_of_mul_lt_mul_left hl hδ.le
  have hh' : a < b*3 := by
    rw [hx',hy',mul_assoc] at hl'
    exact_mod_cast lt_of_mul_lt_mul_left hl' hδ.le
  change 0 < D.rootMultiplicity z at hm
  obtain ⟨rfl,hk'⟩ := arithmetic ha hb hl'' hh' (k := k) (by omega) (by omega) hv' he
  refine ⟨b,z,hb,by omega,by rw [hx',hy']; simp [mul_comm],?_,?_⟩
  · change 8*b+D.rootMultiplicity z = 48
    omega
  intro h₂ h₅
  by_contra hne
  have hh := hg.order_bound hne
  rw [hd,hk] at hh
  interval_cases b <;> omega

end J2.Seven348.Common
