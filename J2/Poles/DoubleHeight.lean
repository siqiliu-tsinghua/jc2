module

public import J2.Poles.TripleHeight

/-! # Outer rows of height twice the exterior degree at clock four -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {E F m n : ℕ}
  {w : Weight} {A : ℤ} {J : K}

theorem no_half_gap (hw : ¬ w 0 ∣ 2*w 1) : Gaps 3 (faceCol w A P) := by
  intro i j hi hj hij
  have hh := nonintegral_gap (fun h => hw (dvd_mul_of_dvd_right h 2)) hi hj hij
  by_contra! h
  have he : j = i+2 := by omega
  obtain ⟨d,hd,hd'⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,hd'] at h₁
  rw [wt_pair,ht',he,Nat.cast_add,Nat.cast_ofNat] at h₂
  exact hw ⟨(d 0:ℤ)-t 0,by linear_combination h₂-h₁⟩

private theorem slope (hx : 0 < w 0) (hy : w 0 < w 1)
    (hu : w 1 < w 0*4) (hd : 2*w 1-w 0 ∣ w 0*4-w 1) :
    ¬ w 0 ∣ 2*w 1 := by
  obtain ⟨d,hd⟩ := hd
  have hp : 0 < d := pos_of_mul_pos_right (by omega : 0 < (2*w 1-w 0)*d) (by omega)
  have hl : d < 3 := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 2*w 1-w 0 by omega)
  rintro ⟨k,hk⟩
  interval_cases d
  · rw [mul_one] at hd
    have : 3 < k := lt_of_mul_lt_mul_left (by omega) hx.le
    have : k < 4 := lt_of_mul_lt_mul_left (by omega) hx.le
    omega
  · have : 2 < k := lt_of_mul_lt_mul_left (by omega) hx.le
    have : k < 3 := lt_of_mul_lt_mul_left (by omega) hx.le
    omega

/-- Only faces touching the original vertical vertex and below slope four
are needed to reach the diagonal and then the half slope. -/
structure LevelOrders (P : Plane K) (m E : ℕ) : Prop where
  ep : 0 < E
  vertex : idx 0 m ∈ P.support
  orders : ∀ ⦃w : Weight⦄, 0 < w 0 → 0 < w 1 → w 0*E < m*w 1 → w 1 < w 0*4 →
    Level w P m → ∀ z : K, E ∣ (faceCol w (m*w 1) P).rootMultiplicity z

private theorem pure_at [CharZero K] [IsAlgClosed K] (hm : m = 2*E) (_he : 0 < E)
    (hv : idx 0 m ∈ P.support) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : Level w P m) (hg : Gaps 3 (faceCol w (m*w 1) P))
    (hts : ∀ z : K, E ∣ (faceCol w (m*w 1) P).rootMultiplicity z) : PureRow w P m 0 := by
  have ht := top_of_mem hp hv (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree hv hx hy
  apply full_multiplicity hf hdeg
  apply le_antisymm ((order_le_degree _ _).trans_eq hdeg)
  by_contra! hz
  obtain ⟨a,_,ha,ha'⟩ := hg.order_at_zero hf (hz.trans_eq hdeg.symm)
  have := Nat.le_of_dvd ha (hts a)
  omega

namespace LevelOrders
variable [CharZero K] [IsAlgClosed K] (h : LevelOrders P m E) (hm : m = 2*E)
include h hm

theorem pure_of_gap (hx : 0 < w 0) (hy : 0 < w 1) (hd : w 0*E < m*w 1)
    (hu : w 1 < w 0*4) (hp : Level w P m) (hg : Gaps 3 (faceCol w (m*w 1) P)) : PureRow w P m 0 := by
  exact pure_at hm h.ep h.vertex hx hy hp hg (h.orders hx hy hd hu hp)

theorem pure_four (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+4 = E+F) (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z := by
  have he := h.ep
  have hd : w 0*E < m*w 1 := by
    rw [hm,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (E:ℤ)*hy + mul_pos (hx.trans hy) (Nat.cast_pos.mpr he : (0:ℤ) < E)
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole hj hn hc h.vertex (by omega) (by omega)
    hx (hx.trans hy) hd hp hh
  have hlt := lt_of_le_of_ne ((order_le_degree _ z).trans_eq hdeg)
    (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  have heq : (faceCol w (m*w 1) P).rootMultiplicity z = E := by
    have hdv := h.orders hx (hx.trans hy) hd (by simpa using hu) hp z
    have := Nat.le_of_dvd hz hdv
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub (hm ▸ dvd_mul_left E 2) hdv)
    omega
  have h₄ : 2*w 1-w 0 ∣ w 0*4-w 1 := by
    apply (mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr he.ne' : (E:ℤ) ≠ 0)).mp
    rw [heq,hm,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hdiv
    convert hdiv using 1
    ring
  exact hh ⟨0,h.pure_of_gap hm hx (hx.trans hy) hd (by simpa using hu) hp
    (no_half_gap (slope hx hy (by simpa using hu) h₄))⟩

theorem half (hp : Level (dir 1 1) P m) (hmono : MonoRow (dir 1 1) P m) :
    Level (dir 2 1) P m := by
  have he := h.ep
  have hh := (hmono.top (dir 2 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let v := blend (dir 1 1) (dir 2 1) u t
  have hx : v 0 = u+2*t := by simp [v,blend]; ring
  have hy : v 1 = u+t := by simp [v,blend]
  rw [show u*(↑m*dir 1 1 1)+t*(↑m*dir 2 1 1) = ↑m*v 1 by rw [hy]; simp; ring] at hb hd
  change Level v P m at hb
  have hgap : Gaps 3 (faceCol v (↑m*v 1) P) :=
    between (p := 1) (by omega) (by omega) (by omega) le_rfl
  have hpos : v 0*E < m*v 1 := by
    rw [hm,Nat.cast_mul,Nat.cast_ofNat]
    have hh' : v 0 < 2*v 1 := by omega
    linear_combination (E:ℤ)*hh'
  have hpure := h.pure_of_gap hm (by omega) (by omega) hpos (by omega) hb hgap
  have hc : PureCorner v P 0 m 0 := by simpa [PureCorner,PureRow,wt_idx] using hpure
  have hm' : MonoRow v P m := by
    simpa [MonoCorner,MonoRow,wt_idx] using pure_corner_zero (by omega) hc
  rw [hm'.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

end LevelOrders

namespace OuterOrders
variable [CharZero K] [IsAlgClosed K] (h : OuterOrders P m E) (hm : m = 2*E)
include h hm

omit hm [CharZero K] [IsAlgClosed K] in
theorem level : LevelOrders P m E where
  ep := h.ep
  vertex := h.vertex
  orders := fun _ hx hy hd _ hp => h.orders hy hx.ne' hd
    (top_of_mem hp h.vertex (by simp [wt_idx]))

theorem pure_of_gap (hx : 0 < w 0) (hy : 0 < w 1) (hd : w 0*E < m*w 1)
    (hp : Level w P m) (hg : Gaps 3 (faceCol w (m*w 1) P)) : PureRow w P m 0 := by
  exact pure_at hm h.ep h.vertex hx hy hp hg
    (h.orders hy hx.ne' hd (top_of_mem hp h.vertex (by simp [wt_idx])))

theorem pure_four (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+4 = E+F) (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z :=
  h.level.pure_four hm hj hn hc hx hy hp

theorem half (hp : Level (dir 1 1) P m) (hmono : MonoRow (dir 1 1) P m) :
    Level (dir 2 1) P m :=
  h.level.half hm hp hmono

end OuterOrders

end J2.Poles
