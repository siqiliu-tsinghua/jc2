module

public import J2.ThreeFives.Gap
public import J2.Cover.Original
public import J2.Poles.OuterClock

/-! # The allowed outer translations before the two units can separate -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Poles Cover Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {r s m n E F : ℕ} {w : Weight} {J z : K} {f : Polynomial K}

theorem early (h : OuterOrders P m E) (hm : m = 2*E) (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+5 = E+F) (hx : 0 < w 0) (hy : 2*w 0 < w 1) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z := by
  have hxy : w 0 < w 1 := by omega
  have he := h.ep
  have hd : w 0*E < m*w 1 := by
    rw [hm,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (E:ℤ)*hxy + mul_pos (hx.trans hxy) (Nat.cast_pos.mpr he : (0:ℤ) < E)
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hxy)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole hj hn hc h.vertex (by omega) (by omega)
    hx (hx.trans hxy) hd hp hh
  have hlt := lt_of_le_of_ne ((order_le_degree _ z).trans_eq hdeg)
    (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  have heq : (faceCol w (m*w 1) P).rootMultiplicity z = E := by
    have hdv := h.orders (hx.trans hxy) hx.ne' hd ht z
    have := Nat.le_of_dvd hz hdv
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub (hm ▸ dvd_mul_left E 2) hdv)
    omega
  have h₄ : 2*w 1-w 0 ∣ w 0*5-w 1 := by
    apply (mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr he.ne' : (E:ℤ) ≠ 0)).mp
    rw [heq,hm,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hdiv
    convert hdiv using 1
    ring
  have hl := Int.le_of_dvd (show 0 < w 0*5-w 1 by omega) h₄
  omega

structure Input (r s : ℕ) (P Q R : Plane K) (f : Polynomial K) (z J : K) : Prop extends
    Poles.Data r s 8 5 16 11 P Q R f J where
  hp : Original 8 3 (r*8) P
  hq : Original 8 3 (s*8) Q
  zn : z ≠ 0
  order : f.rootMultiplicity z = 5

theorem input {H : Plane K} (h : Branch P Q H z 56 r s 40 16 8 3 8 5 5) :
    ∃ U V W : Plane K, ∃ f a J, Input r s U V W f a J := by
  obtain ⟨b,d,J,hb,hd,g⟩ := face_coordinates h
  have h₁ := (Cover.level (B := 16) (g := 56) (u := 8) (v := 3) (D := 8) (γ := 11) rfl (by decide) h.degrees.left h.leading_left.bound).C_mul b
  have h₂ := (Cover.level (B := 16) (g := 56) (u := 8) (v := 3) (D := 8) (γ := 11) rfl (by decide) h.degrees.right h.leading_right.bound).C_mul d
  have hm := h.degrees.left_pos
  obtain ⟨a,ha,ho,_⟩ := orbit h
  have hh : MonicY (C b*reindex (mixed (↑(8:ℕ)) (↑(3:ℕ))) (↑(r*8:ℕ)) 1 P) (r*16) := by
    refine ⟨h₁.axis_of_level (by decide),?_⟩
    have hd' : ((GD.unitLeading (col H))^r).natDegree = r*16 := by rw [Polynomial.natDegree_pow,g.degree]
    change Bound (dir 1 11) _ (↑(r*16:ℕ)*11) at h₁
    rw [h₁.slice_corner,g.first,← hd',Polynomial.coeff_natDegree,(g.monic.pow r).leadingCoeff,map_one]
  obtain ⟨R,hr⟩ := table hh (Nat.mul_pos hm (by decide)) (by decide : 0 < 11) h₁ h₂
  exact ⟨_,_,R,_,_,J,g.withTable hr,original h.minimal.keller h.leading_left.bound hb,
    original h.minimal.keller.swap h.leading_right.bound hd,ha,ho a rfl⟩

namespace Input
variable (h : Input r s P Q R f z J)
include h

theorem orders : Outward P (↑(r*8:ℕ)) Q (↑(s*8:ℕ)) (↑(s*8:ℕ)) ∧
    RightOrders P (2*(r*8)) (r*8) := by
  rw [show 2*(r*8) = r*16 by omega]
  exact h.toFace.outward (by decide) (by decide) (by decide)
    (z := z) (by rw [h.order]; decide) (by rw [h.order]; decide)

theorem before (hx : 0 < w 0) (hy : 2*w 0 < w 1) (hp : Level w P (r*16)) :
    ∃ b : K, PureRow w P (r*16) b := by
  have hh := (h.outer_orders (by decide) (by decide) (by decide) (z := z)
    (by rw [h.order]; decide) (by rw [h.order]; decide)).2
  exact early hh (by omega) h.equation h.jn (by rw [Nat.sub_add_cancel h.bound,add_mul]) hx hy hp

omit [IsAlgClosed K] in
theorem aligned {l : ℕ} {v : K} (hp : PureRow (dir 1 l) P (r*16) v) (hne : v ≠ 0) :
    3 ∣ l+1 := by
  have hm : 0 < r*16 := Nat.mul_pos (by have := h.left; omega) (by decide)
  obtain ⟨b,hb,he⟩ := hp
  have hh := coeff_second_power hne hm hb
  rw [← he,faceCol] at hh
  obtain ⟨d,ht,hy⟩ := profile_hit (i := 1) hh
  obtain ⟨hd,hw⟩ := mem_face_iff.mp ht
  rw [wt_dir,dir_one,hy,Nat.cast_sub hm,Nat.cast_one,mul_one,sub_mul,one_mul] at hw
  have hr := h.hp.grid _ hd
  rw [hy] at hr
  omega

theorem descend {l : ℕ} (hl : 2 ≤ l) (hu : l ≤ 11) (hp : Level (dir 1 l) P (r*16)) :
    ∃ U V W, Input r s U V W f z J ∧ Level (dir 1 2) U (2*(r*8)) := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base =>
    rw [show 2*(r*8) = r*16 by omega]
    exact ⟨_,_,_,h,hp⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := h.before (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have ok {U : Plane K} {t : ℕ} (ho : Original 8 3 t U) :
        Original 8 3 t (subst (x K) (shiftY (k+1) a) U) := by
      by_cases hz : a = 0
      · simpa [hz,shiftY] using ho
      have hg := h.aligned ha hz
      have hne : k+1 ≠ 5 := by
        intro he
        rw [he] at hp ha
        have hv := h.orders.2.vertex
        rw [show 2*(r*8) = r*16 by omega] at hv
        exact hz (h.hp.no_unit rfl (by decide) (by have := h.left; omega) hv hp ha)
      rcases (show k+1 = 8 ∨ k+1 = 11 by omega) with he|he
      · exact ho.shift (n := 0) he a
      exact ho.shift (n := 1) he a
    have hs : Input r s _ _ _ f z J := ⟨h.toData.shear (by omega) hu a,ok h.hp,ok h.hq,h.zn,h.order⟩
    refine ih hs (by omega) (advance hb hf (by have := h.left; omega) (by simp) rfl (by simp) ?_)
    intro u t hu' ht hh
    apply hs.before _ _ hh
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hk' : (2:ℤ) ≤ k := by omega
      nlinarith

end Input

end J2.ThreeFives
