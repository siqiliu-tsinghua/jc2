module

public import J2.Local.Transport
public import J2.Mixed
public import J2.NextFace

/-!
# Local brackets on the whole upper sector

The exterior powers E and F shift the origin of each Newton polygon.
A second Euler identity compares two weights on a common face, including
a vertical weight where a one-variable column would lose information.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w v : Weight}
  {E F B L c a b d e u t : ℤ} {f g j : Polynomial K}

theorem radial_euler (h : IsWeightedHomogeneous w P a) (E : ℤ) :
    ((a-w 0*E:ℤ):Plane K)*P =
      (w 1:Plane K)*(y K*pderiv 1 P)-(w 0:Plane K)*radial E P := by
  rw [Int.cast_sub, Int.cast_mul,radial]
  linear_combination -euler h

theorem local_extrema [CharZero K]
    (hc : localJac E F (face w a P) (face w b Q) = 0)
    (hf : Top v (face w a P) d) (hk : Top v (face w b Q) e) :
    (a-w 0*E)*(e-v 0*F) = (b-w 0*F)*(d-v 0*E) := by
  let A := face v d (face w a P)
  let C' := face v e (face w b Q)
  have he : localJac E F A C' = 0 := by
    rw [show localJac E F A C' = _ from (hf.bound.face_localJac hk.bound E F).symm,
      hc,map_zero]
  apply Int.cast_injective (α := Plane K)
  apply mul_right_cancel₀ (mul_ne_zero (show A ≠ 0 from hf.ne) (show C' ≠ 0 from hk.ne))
  have ha : IsWeightedHomogeneous w A a := homogeneous_subface (homogeneous_face _ _ _) v d
  have hb : IsWeightedHomogeneous w C' b := homogeneous_subface (homogeneous_face _ _ _) v e
  have hd : IsWeightedHomogeneous v A d := homogeneous_face _ _ _
  have ht : IsWeightedHomogeneous v C' e := homogeneous_face _ _ _
  rw [Int.cast_mul,Int.cast_mul,mul_mul_mul_comm _ _ A C',
    mul_comm A C',mul_mul_mul_comm _ _ C' A,
    radial_euler ha,radial_euler hb,radial_euler hd,radial_euler ht]
  unfold localJac at he
  linear_combination ((w 1:Plane K)*v 0-w 0*v 1)*y K*he

/-- Proportional weighted degrees measured at two different origins. -/
def Guides (P : Plane K) (E : ℤ) (Q : Plane K) (F B : ℤ) : Prop :=
  ∀ ⦃v a b⦄, 0 < v 1 → v 0*E < a → Top v P a → Top v Q b →
    E*(b-v 0*F) = B*(a-v 0*E)

/-- A mixed column tall enough to give a strict gap above the source. -/
structure Tall (P : Plane K) (E c : ℤ) (f : Polynomial K) : Prop where
  pos : 0 < E
  defect : 0 < c
  first : Layer 0 1 E P E f
  mixed : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree
  height : E < c*f.natDegree

theorem Tall.up (h : Tall P E c f) : 0 < f.natDegree := by
  have ht := h.height
  have := h.pos
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,mul_zero] at ht
  omega

theorem Tall.strict (h : Tall P E c f) (hw : 0 < w 1) (hp : Top w P a) :
    E*w 1 < c*a := by
  obtain ⟨m,hm,he,hd⟩ := h.first.top.faceCol_term (by decide)
  rw [faceCol,h.first.row] at hd
  rw [wt_inward] at he
  have hx := hp.bound _ hm
  rw [wt_pair,hd,show m 0 = 0 by omega,Nat.cast_zero,zero_mul,zero_add] at hx
  exact (mul_lt_mul_of_pos_right h.height hw).trans_le
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx h.defect.le)

theorem Tall.inside (h : Tall P E c f) (hw : 0 < w 1)
    (hp : Top w P a) (hv : 0 < v 1) (hP : Top v P u)
    (hpv : v 0*E < u) (hd : w 0*v 1 < v 0*w 1) : w 0*E < a := by
  rcases le_or_gt (w 0) 0 with hle|hpos
  · have h₁ := h.strict hw hp
    have h₂ := mul_pos h.pos hw
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hle h.pos.le)
      (pos_of_mul_pos_right (h₂.trans h₁) h.defect.le)
  have hv' := pos_of_mul_pos_left ((mul_pos hpos hv).trans hd) hw.le
  obtain ⟨m,hm,he⟩ := hP.realized
  have hm' := hp.bound m hm
  rw [wt_pair] at he hm'
  apply lt_of_mul_lt_mul_left _ hv'.le
  linear_combination v 0*hm' - w 0*he + w 0*hpv +
    mul_le_mul_of_nonneg_right hd.le (Int.natCast_nonneg (m 1))

theorem Tall.gap (h : Tall P E c f)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c))
    (hn : localJac E F P Q ≠ 0) (hl : L ≤ E+B)
    (hw : 0 < w 1) (ha : w 0*E < a) (hp : Top w P a) (_hq : Top w Q b)
    (he : E*(b-w 0*F) = B*(a-w 0*E)) :
    ∃ l, Bound w (localJac E F P Q) l ∧ l < a+b-w 1 := by
  obtain ⟨l,ht⟩ := top_exists w hn
  have h₁ := hj hw ha hp ht
  refine ⟨l,ht.bound,lt_of_mul_lt_mul_left ?_ h.pos.le⟩
  linear_combination h₁ - he + h.strict hw hp +
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ha.le)

variable [CharZero K]

theorem Tall.rotate (h : Tall P E c f)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c))
    (hn : localJac E F P Q ≠ 0) (hl : L ≤ E+B)
    (hv : 0 < v 1) (hP : Top v P u) (hQ : Top v Q t) (hpos : v 0*E < u)
    (hw : 0 ≤ w 1) (hdet : w 0*v 1 < v 0*w 1)
    (hp : Top w P a) (hq : Top w Q b)
    (hf : Top v (face w a P) d) (hk : Top v (face w b Q) e)
    (he : E*(b-w 0*F) = B*(a-w 0*E)) (he' : E*(e-v 0*F) = B*(d-v 0*E)) :
    E*(t-v 0*F) = B*(u-v 0*E) := by
  induction hs : (u+t-(d+e)).toNat using Nat.strong_induction_on generalizing w a b d e with
  | h n ih =>
    have h₁ := hP.subface_le hf
    have h₂ := hQ.subface_le hk
    by_cases hh : u+t ≤ d+e
    · rw [show u = d by omega,show t = e by omega]
      exact he'
    have hbound : ¬Bound v (P*Q) (d+e) := fun hz => hh ((hP.mul hQ).le hz)
    obtain ⟨r,s,hr,ht,hb,m,hm,hm'⟩ :=
      (hp.mul hq).bound.next (hp.refine_mul hq hf hk).bound hbound
    obtain ⟨hp',hq'⟩ := hp.upper_next hq hf hk hb
    obtain ⟨d',hf'⟩ := top_exists v hp'.ne
    obtain ⟨e',hk'⟩ := top_exists v hq'.ne
    have hle := (hp'.refine_mul hq' hf' hk').bound
    rw [show r*a+s*d+(r*b+s*e) = r*(a+b)+s*(d+e) by ring] at hle
    have hlt := hm'.trans_le (hle m hm)
    let w' := blend w v r s
    have hw' : 0 < w' 1 := add_pos_of_nonneg_of_pos (mul_nonneg hr.le hw) (mul_pos ht hv)
    have hd' : w' 0*v 1 < v 0*w' 1 := by
      dsimp [w',blend]
      linear_combination r*hdet
    have ha' : w' 0*E < r*a+s*d := h.inside hw' hp' hv hP hpos hd'
    have heq : E*(r*b+s*e-w' 0*F) = B*(r*a+s*d-w' 0*E) := by
      dsimp [w',blend]
      linear_combination r*he + s*he'
    obtain ⟨l,hb',hl'⟩ := h.gap hj hn hl hw' ha' hp' hq' heq
    have hc : localJac E F (face w' (r*a+s*d) P) (face w' (r*b+s*e) Q) = 0 := by
      rw [← hp'.bound.face_localJac hq'.bound]
      exact hb'.face_zero hl'
    have hei := local_extrema hc hf' hk'
    have he'' : E*(e'-v 0*F) = B*(d'-v 0*E) := by
      apply mul_left_cancel₀ (sub_pos.mpr ha').ne'
      linear_combination E*hei + (d'-v 0*E)*heq
    exact ih (u+t-(d'+e')).toNat (by omega) hw'.le hd' hp' hq' hf' hk' heq he'' rfl

omit [CharZero K] in
theorem Layer.initial (k : Layer 0 1 F Q B g) (hv : 0 < v 1) :
    Top v (face (inward 0 1) (B-1*F) Q) ((F-B)*v 0+g.natDegree*v 1) := by
  have ht := profile_top (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by decide : inward 0 1 0 ≠ 0) k.top.ne
  change Top _ _ (↑(col (face (inward 0 1) (B-1*F) Q)).natDegree) at ht
  rw [k.row] at ht
  obtain ⟨m,hm,he⟩ := ht.realized
  have hfix (d) (hd : d ∈ (face (inward 0 1) (B-1*F) Q).support) :
      (d 0:ℤ) = F-B := by
    have hh := (mem_face_iff.mp hd).2
    rw [wt_inward] at hh
    omega
  rw [wt_axis] at he
  apply top_of_mem _ hm (by rw [wt_pair,hfix _ hm,he])
  intro d hd
  have hh := ht.bound d hd
  rw [wt_axis] at hh
  rw [wt_pair,hfix _ hd]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hh hv.le) _

variable [IsAlgClosed K]

theorem Tall.guide (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c)) :
    Guides P E Q F B := by
  have hd := h.first.other_degree h.pos h.up h.mixed h.defect k l hr
  have hl := l.top.le (h.first.jac_bound k)
  intro v u t hv hpos hp hq
  refine h.rotate hj l.top.nonzero (by omega) hv hp hq hpos (by decide) ?_
    h.first.top k.top (h.first.initial hv) (k.initial hv) ?_ ?_
  · simp; exact hv
  · simp; ring
  · linear_combination v 1*hd

omit [IsAlgClosed K] in
theorem Tall.divides (h : Tall P E c f) (ht : Guides P E Q F B)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c))
    (hw : 0 < w 1) (hx : w 0 ≠ 0) (ha : w 0*E < a) (hp : Top w P a)
    (z : K) : E ∣ B*((faceCol w a P).rootMultiplicity z:ℤ) := by
  rcases Nat.eq_zero_or_pos (faceCol w a P).natDegree with hd|hd
  · have hle := order_le_degree (faceCol w a P) z
    rw [show (faceCol w a P).rootMultiplicity z = 0 by omega,Nat.cast_zero,mul_zero]
    exact dvd_zero E
  obtain ⟨b,hq⟩ := top_exists w k.top.nonzero
  have he := ht hw ha hp hq
  have hl := l.top.le (h.first.jac_bound k)
  obtain ⟨r,hr,hr'⟩ := h.gap hj l.top.nonzero (by omega) hw ha hp hq he
  have he' := (hp.localRel hq hr hr').orders (sub_pos.mpr ha) (hp.faceCol_ne hx)
    (hq.faceCol_ne hx) hd z
  refine ⟨(faceCol w b Q).rootMultiplicity z,?_⟩
  apply mul_left_cancel₀ (sub_pos.mpr ha).ne'
  linear_combination -E*he' - ((faceCol w a P).rootMultiplicity z:ℤ)*he

theorem Tall.transfer (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c))
    (hw : 0 < w 1) (hx : w 0 ≠ 0) (ha : w 0*E < a) (hp : Top w P a)
    (z : K) (hz : E ∣ (L-c)*((faceCol w a P).rootMultiplicity z:ℤ)) :
    E ∣ c*((faceCol w a P).rootMultiplicity z:ℤ) := by
  induction hs : (E+B-L).toNat using Nat.strong_induction_on generalizing Q F B g L j with
  | h n ih =>
    have hq := h.guide k l hr hj
    have hd := h.divides hq k l hj hw hx ha hp z
    have hle := l.top.le (h.first.jac_bound k)
    rcases (show L ≤ E+B by omega).eq_or_lt with heq|hlt
    · have ht := dvd_add (dvd_mul_right E ((faceCol w a P).rootMultiplicity z:ℤ)) hd
      rw [← add_mul,← heq] at ht
      rw [sub_mul] at hz
      exact (dvd_sub_right ht).mp hz
    · rw [← sub_zero L] at hr
      obtain ⟨V,T,B',L',g',j',k',l',hr',hdrop,r,d,ht,hL,he⟩ :=
        local_improve h.first k l (by decide) h.pos h.up hr (by omega)
      rw [sub_zero] at hr'
      refine ih (E+B'-L').toNat (by omega) k' l' hr' ?_ ?_ rfl
      · intro v A D hv hpos hP hD
        rw [he] at hD
        have hn : d ≠ 0 := by
          intro hz
          exact hD.nonzero (by simp [hz])
        obtain ⟨H,hH⟩ := top_exists v k.top.nonzero
        obtain ⟨M,hM⟩ := top_exists v l.top.nonzero
        have hx' : Top v (x K) (v 0) :=
          top_of_homogeneous (isWeightedHomogeneous_X K v 0) (X_ne_zero _)
        have he' := hD.unique ((hx'.pow (T-((r:ℤ)+1)*F).toNat).mul
          (((hH.pow r).mul hM).C_mul hn))
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr ht)] at he'
        rw [he',hL]
        linear_combination (r:ℤ)*hq hv hpos hP hH + hj hv hpos hP hM
      · rw [hL,add_sub_assoc,add_mul,mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_right hd _) hz

/-- A single monomial source gives two independent divisibilities
on every upper face of positive shifted degree. -/
theorem Tall.outer {i : ℕ} {J : K} (h : Tall P E c f) (k : Layer 0 1 F Q F g)
    (hn : J ≠ 0) (hi : (i:ℤ) = E+F-c)
    (he : localJac E F P Q = C J*x K^i) :
    Guides P E Q F F ∧
    ∀ ⦃w a⦄, 0 < w 1 → w 0 ≠ 0 → w 0*E < a → Top w P a → ∀ z : K,
      E ∣ F*((faceCol w a P).rootMultiplicity z:ℤ) ∧
      E ∣ c*((faceCol w a P).rootMultiplicity z:ℤ) := by
  have l : Layer 0 1 (E+F) (localJac E F P Q) c (Polynomial.C J) := by
    rw [he]
    have ht := (layer_border (P := C J) (f := Polynomial.C J) (by simp)
      (Polynomial.C_ne_zero.mpr hn) c).pad (L := E+F) (by omega)
    rw [← hi,Int.toNat_natCast,mul_comm] at ht
    exact ht
  have hj : Guides P E (localJac E F P Q) (E+F-c) (c-c) := by
    intro v a b _ _ _ hq
    rw [he] at hq
    have hx : Top v (x K) (v 0) :=
      top_of_homogeneous (isWeightedHomogeneous_X K v 0) (X_ne_zero _)
    rw [hq.unique ((hx.pow i).C_mul hn),hi]
    ring
  have hr : RowRel E (c-c) f (Polynomial.C J) := by rw [sub_self]; exact rowRel_C _ _ _
  have ht := h.guide k l hr hj
  refine ⟨ht,?_⟩
  intro w a hw hx ha hp z
  exact ⟨h.divides ht k l hj hw hx ha hp z,h.transfer k l hr hj hw hx ha hp z (by simp)⟩

end J2
