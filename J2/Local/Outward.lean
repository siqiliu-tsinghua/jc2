module

public import J2.Local.Sector

/-! # Continuing the local face ratio past the horizontal direction -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w v : Weight}
  {E F B L c a b d e u t : ℤ} {f g j : Polynomial K}

/-- The common face ratio in both half-planes, as long as the shifted
degree is positive. -/
def Outward (P : Plane K) (E : ℤ) (Q : Plane K) (F B : ℤ) : Prop :=
  ∀ ⦃v a b⦄, 0 < v 1 ∨ 0 < v 0 → v 0*E < a → Top v P a → Top v Q b →
    E*(b-v 0*F) = B*(a-v 0*E)

theorem Outward.upper (h : Outward P E Q F B) : Guides P E Q F B :=
  fun _ _ _ hv => h (.inl hv)

theorem Tall.right_gap (h : Tall P E c f)
    (hj : Outward P E (localJac E F P Q) (E+F-c) (L-c))
    (hn : localJac E F P Q ≠ 0) (hl : L ≤ E+B)
    (hw : 0 < w 0) (ha : w 0*E < a) (hp : Top w P a) (_hq : Top w Q b)
    (he : E*(b-w 0*F) = B*(a-w 0*E)) :
    ∃ l, Bound w (localJac E F P Q) l ∧ l < a+b-w 1 := by
  obtain ⟨l,ht⟩ := top_exists w hn
  have h₁ := hj (.inr hw) ha hp ht
  have hs : E*w 1 < c*a := by
    rcases lt_or_ge 0 (w 1) with hn|hn
    · exact h.strict hn hp
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos h.pos.le hn)
      (mul_pos h.defect ((mul_pos hw h.pos).trans ha))
  refine ⟨l,ht.bound,lt_of_mul_lt_mul_left ?_ h.pos.le⟩
  linear_combination h₁ - he + hs +
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ha.le)

variable [CharZero K]

theorem Tall.right_rotate (h : Tall P E c f)
    (hj : Outward P E (localJac E F P Q) (E+F-c) (L-c))
    (hn : localJac E F P Q ≠ 0) (hl : L ≤ E+B)
    (hv : 0 < v 0) (hP : Top v P u) (hQ : Top v Q t) (hpos : v 0*E < u)
    (hw : 0 < w 0) (hdet : w 0*v 1 < v 0*w 1)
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
    have hw' : 0 < w' 0 := add_pos (mul_pos hr hw) (mul_pos ht hv)
    have hd' : w' 0*v 1 < v 0*w' 1 := by
      dsimp [w',blend]
      linear_combination r*hdet
    have ha' : w' 0*E < r*a+s*d := by
      obtain ⟨m,hm,he⟩ := hP.realized
      have hm' := hp'.bound m hm
      rw [wt_pair] at he hm'
      apply lt_of_mul_lt_mul_left _ hv.le
      linear_combination v 0*hm' - w' 0*he + w' 0*hpos +
        mul_le_mul_of_nonneg_right hd'.le (Int.natCast_nonneg (m 1))
    have heq : E*(r*b+s*e-w' 0*F) = B*(r*a+s*d-w' 0*E) := by
      dsimp [w',blend]
      linear_combination r*he + s*he'
    obtain ⟨l,hb',hl'⟩ := h.right_gap hj hn hl hw' ha' hp' hq' heq
    have hc : localJac E F (face w' (r*a+s*d) P) (face w' (r*b+s*e) Q) = 0 := by
      rw [← hp'.bound.face_localJac hq'.bound]
      exact hb'.face_zero hl'
    have hei := local_extrema hc hf' hk'
    have he'' : E*(e'-v 0*F) = B*(d'-v 0*E) := by
      apply mul_left_cancel₀ (sub_pos.mpr ha').ne'
      linear_combination E*hei + (d'-v 0*E)*heq
    exact ih (u+t-(d'+e')).toNat (by omega) hw' hd' hp' hq' hf' hk' heq he'' rfl

variable [IsAlgClosed K]

theorem Tall.outward (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : Outward P E (localJac E F P Q) (E+F-c) (L-c)) :
    Outward P E Q F B := by
  have ht := h.guide k l hr hj.upper
  intro v u t hv hpos hP hQ
  by_cases hy : 0 < v 1
  · exact ht hy hpos hP hQ
  have hv' := hv.resolve_left hy
  let w := dir 1 c
  have hx : 0 < w 0 := by simp [w]
  have hc : 0 < w 1 := h.defect
  obtain ⟨a,hp⟩ := top_exists w h.first.top.nonzero
  obtain ⟨b,hq⟩ := top_exists w k.top.nonzero
  have ha : w 0*E < a := by
    have hh := h.strict hc hp
    simp only [w,dir_one] at hh
    rw [show w 0 = 1 from rfl,one_mul]
    exact lt_of_mul_lt_mul_left (by rwa [mul_comm E] at hh) h.defect.le
  have he := ht hc ha hp hq
  obtain ⟨d,hf⟩ := top_exists v hp.ne
  obtain ⟨e,hk⟩ := top_exists v hq.ne
  have hl : L ≤ E+B := by have := l.top.le (h.first.jac_bound k); omega
  apply h.right_rotate hj l.top.nonzero hl hv' hP hQ hpos hx _ hp hq hf hk he
  · obtain ⟨_,hb,hle⟩ := h.right_gap hj l.top.nonzero hl hx ha hp hq he
    have hz : localJac E F (face w a P) (face w b Q) = 0 := by
      rw [← hp.bound.face_localJac hq.bound]
      exact hb.face_zero hle
    apply mul_left_cancel₀ (sub_pos.mpr ha).ne'
    linear_combination E*(local_extrema hz hf hk) + (d-v 0*E)*he
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hy)) (mul_pos hv' hc)

omit [IsAlgClosed K] in
theorem Tall.right_divides (h : Tall P E c f) (ht : Outward P E Q F B)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hj : Outward P E (localJac E F P Q) (E+F-c) (L-c))
    (hw : 0 < w 0) (ha : w 0*E < a) (hp : Top w P a)
    (z : K) : E ∣ B*((faceCol w a P).rootMultiplicity z:ℤ) := by
  rcases Nat.eq_zero_or_pos (faceCol w a P).natDegree with hd|hd
  · have hle := order_le_degree (faceCol w a P) z
    rw [show (faceCol w a P).rootMultiplicity z = 0 by omega,Nat.cast_zero,mul_zero]
    exact dvd_zero E
  obtain ⟨b,hq⟩ := top_exists w k.top.nonzero
  have he := ht (.inr hw) ha hp hq
  have hl := l.top.le (h.first.jac_bound k)
  obtain ⟨r,hr,hr'⟩ := h.right_gap hj l.top.nonzero (by omega) hw ha hp hq he
  have he' := (hp.localRel hq hr hr').orders (sub_pos.mpr ha) (hp.faceCol_ne hw.ne')
    (hq.faceCol_ne hw.ne') hd z
  refine ⟨(faceCol w b Q).rootMultiplicity z,?_⟩
  apply mul_left_cancel₀ (sub_pos.mpr ha).ne'
  linear_combination -E*he' - ((faceCol w a P).rootMultiplicity z:ℤ)*he

theorem Tall.right_transfer (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : Outward P E (localJac E F P Q) (E+F-c) (L-c))
    (hw : 0 < w 0) (ha : w 0*E < a) (hp : Top w P a)
    (z : K) (hz : E ∣ (L-c)*((faceCol w a P).rootMultiplicity z:ℤ)) :
    E ∣ c*((faceCol w a P).rootMultiplicity z:ℤ) := by
  induction hs : (E+B-L).toNat using Nat.strong_induction_on generalizing Q F B g L j with
  | h n ih =>
    have hq := h.outward k l hr hj
    have hd := h.right_divides hq k l hj hw ha hp z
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
on every right face of positive shifted degree. -/
theorem Tall.right_orders {i : ℕ} {J : K} (h : Tall P E c f) (k : Layer 0 1 F Q F g)
    (hn : J ≠ 0) (hi : (i:ℤ) = E+F-c)
    (he : localJac E F P Q = C J*x K^i) :
    Outward P E Q F F ∧
    ∀ ⦃w a⦄, 0 < w 0 → w 0*E < a → Top w P a → ∀ z : K,
      E ∣ F*((faceCol w a P).rootMultiplicity z:ℤ) ∧
      E ∣ c*((faceCol w a P).rootMultiplicity z:ℤ) := by
  have l : Layer 0 1 (E+F) (localJac E F P Q) c (Polynomial.C J) := by
    rw [he]
    have ht := (layer_border (P := C J) (f := Polynomial.C J) (by simp)
      (Polynomial.C_ne_zero.mpr hn) c).pad (L := E+F) (by omega)
    rw [← hi,Int.toNat_natCast,mul_comm] at ht
    exact ht
  have hj : Outward P E (localJac E F P Q) (E+F-c) (c-c) := by
    intro v a b _ _ _ hq
    rw [he] at hq
    have hx : Top v (x K) (v 0) :=
      top_of_homogeneous (isWeightedHomogeneous_X K v 0) (X_ne_zero _)
    rw [hq.unique ((hx.pow i).C_mul hn),hi]
    ring
  have hr : RowRel E (c-c) f (Polynomial.C J) := by rw [sub_self]; exact rowRel_C _ _ _
  have ht := h.outward k l hr hj
  refine ⟨ht,?_⟩
  intro w a hw ha hp z
  exact ⟨h.right_divides ht k l hj hw ha hp z,h.right_transfer k l hr hj hw ha hp z (by simp)⟩

end J2
