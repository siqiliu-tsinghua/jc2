module

public import J2.Twenty345.Input
public import J2.Minors.AtNode
public import J2.Twin.Quadratic

/-! # The zeroth and second moments at a triple centre, and the first at a double -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] {P Q R G : Plane K} {f A B D : K[X]}
    {J z u v c : K} {m i j : ℕ}

private theorem strip (hc : c ≠ 0)
    (hd : D.degree < m) (hr : D.coeff (m-1) = 0) (hv : A ∣ C c*B-D) :
    ∃ S : K[X], S.degree < m ∧ S.coeff (m-1) = 0 ∧ A ∣ B-S := by
  refine ⟨C c⁻¹*D,by rw [degree_C_mul (inv_ne_zero hc)]; exact hd,by rw [coeff_C_mul,hr,mul_zero],?_⟩
  have h := dvd_mul_of_dvd_right hv (C c⁻¹)
  rwa [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h

/-- The order is doubled so that a single tangent factor may cost three steps. -/
def Window (P Q : Plane K) (z u : K) (m base step limit : ℕ) : Prop :=
  ∀ {G : Plane K} {i j : ℕ} {v : K}, j ≤ 4 → OrderAt z u j G →
    Value (center z P) (center z (G*Q)) m 128 i v →
    (2*i < base+step*j → v = 0) ∧ (2*i = base+step*j → j ≤ limit → v ≠ 0)

variable [CharZero K] [IsAlgClosed K]

theorem triple_window_face (h : Face 2 3 5 4 20 P Q f J) (hz : f.rootMultiplicity z = 3) :
    ∃ u, Window P Q z u 6 12 3 2 := by
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced
    (a := 3) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨u,T,w⟩ := path.carry
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hf
  have he := t.endForm g path h.first h.second (h.centered z) hf (d := 1) rfl (by decide) rfl
  have hn : (↑(2:ℕ):K)*J/↑(1:ℕ) ≠ 0 := by norm_num [h.jn]
  refine ⟨u,?_⟩
  intro G i j v hj hd hv
  obtain ⟨W,hw,c,hc,hW⟩ := hd.triple (zoom 3 2 T)
  constructor
  · intro hi
    exact w.early hv (by decide) (by decide : 0 < 3) (by decide : 0 < 2)
      (n := 9) t.first t.second (d := 3*j) ⟨W,hw⟩ (by omega) (by omega)
  intro hi hl h₀
  obtain ⟨L,hL,hv',hl'⟩ := w.leading hv (by decide) (by decide : 0 < 3) (by decide : 0 < 2)
    (n := 9) t.first t.second hw (by omega) (by omega) he.da
  rw [h₀,zero_mul] at hv'
  rw [hW,mul_assoc] at hl'
  obtain ⟨S,hS,hs,hs'⟩ := strip hc hL hv' hl'
  rcases (show j = 0 ∨ j = 2 by omega) with rfl|rfl
  · rw [pow_zero,one_mul] at hs'
    have ha := he.triple hF hn hS (v := 0) (by rw [zero_mul]; exact hs) hs'
    norm_num [h.jn] at ha
  exact he.quadratic hn hS hs hs'

theorem double_window_face (h : Face 2 3 5 4 20 P Q f J) (hz : f.rootMultiplicity z = 2) :
    ∃ u, Window P Q z u 4 14 4 0 := by
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced
    (a := 7) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨u,T,w⟩ := path.carry
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hf
  have he := t.endForm g path h.first h.second (h.centered z) hf (d := 1) rfl (by decide) rfl
  refine ⟨u,?_⟩
  intro G i j v hj hd hv
  constructor
  · intro hi
    exact w.early hv (by decide) (by decide : 0 < 7) (by decide : 0 < 3)
      (n := 6) t.first t.second (hd.double _) (by omega) (by omega)
  intro hi hl h₀
  obtain rfl : j = 0 := by omega
  obtain ⟨W,hW,hn⟩ := hd
  rw [pow_zero,one_mul] at hW
  subst W
  obtain ⟨L,hL,hv',hl'⟩ := w.leading hv (by decide) (by decide : 0 < 7) (by decide : 0 < 3)
    (n := 6) t.first t.second (d := 0) (by rw [pow_zero,one_mul]) (by omega) (by decide) he.da
  rw [h₀,zero_mul] at hv'
  rw [test_border (by decide) (by decide)] at hl'
  obtain ⟨S,hS,hs,hs'⟩ := strip hn hL hv' hl'
  have ha := he.double hF hS (v := 0) (by rw [zero_mul]; exact hs) hs'
  norm_num [h.jn] at ha

theorem triple_window (h : Twenty P Q R f J) (hz : f.rootMultiplicity z = 3) :
    ∃ u, Window P Q z u 6 12 3 2 :=
  triple_window_face h.toFace hz

theorem double_window (h : Twenty P Q R f J) (hz : f.rootMultiplicity z = 2) :
    ∃ u, Window P Q z u 4 14 4 0 :=
  double_window_face h.toFace hz

end J2.Twenty345
