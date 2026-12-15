module

public import J2.Transfer.Branch
public import J2.Center
public import J2.Path.Segment

/-! # Propagation across a translated horizontal vertex -/

@[expose] public section
noncomputable section
namespace J2.HorizontalStep
open MvPolynomial

variable {K : Type*} [Field K] {P Q V : Plane K} {z : K} {ω v w : Weight}
    {A T B m n d e l : ℤ}

theorem jac_translate (z : K) (P Q : Plane K) :
    jac (translateX z P) (translateX z Q) = translateX z (jac P Q) := by
  rw [translateX,jac_subst,jac_y,map_add,pderiv_C,add_zero]
  simp [x]

theorem horizontal (h : Top (axis 1) P m) (z : K) :
    Top (axis 1) (translateX z P) m ∧
    face (axis 1) m (translateX z P) = translateX z (face (axis 1) m P) := by
  have hu : IsWeightedHomogeneous (axis 1) (x K+C z) (axis 1 0) :=
    (isWeightedHomogeneous_X _ _ _).add (isWeightedHomogeneous_C (axis 1) z)
  have hv := isWeightedHomogeneous_X K (axis 1) 1
  have he := h.bound.face_subst (bound_of_homogeneous hu) (bound_of_homogeneous hv)
  rw [hu.weightedHomogeneousComponent_same,hv.weightedHomogeneousComponent_same] at he
  exact ⟨⟨h.bound.subst (bound_of_homogeneous hu) (bound_of_homogeneous hv),
    he.trans_ne ((map_ne_zero_iff _ (translateX_auto z).1).mpr h.ne)⟩,he⟩

theorem interchange (hv : Top v P d)
    (hc : Top w (face v d P) m) : Top v (face w m P) d := by
  obtain ⟨i,hi⟩ := MvPolynomial.support_nonempty.mpr hc.ne
  obtain ⟨hi,he⟩ := mem_face_iff.mp hi
  obtain ⟨hi,hf⟩ := mem_face_iff.mp hi
  exact top_of_mem (fun _ hx => hv.bound _ (mem_face_iff.mp hx).1)
    (mem_face_iff.mpr ⟨hi,he⟩) hf

/-- The first side through a translated horizontal vertex. -/
structure Vertex (ω : Weight) (P : Plane K) (A : ℤ) (z : K)
    (v : Weight) (m d : ℤ) : Prop where
  original : Bound ω P A
  after : After ω (axis 1)
  level : Top (axis 1) P m
  edge : Top v (translateX z P) d
  meets : Top (axis 1) (face v d (translateX z P)) m
  high : 0 < m
  pos : 0 < d
  strict : A*(v 0+v 1) < (ω 0+ω 1)*d

/-- The additional weight and commutation conditions at that side. -/
def Follows (P : Plane K) (A : ℤ) (z : K) (v : Weight) (d : ℤ) (V : Plane K) (T : ℤ) : Prop :=
  ∃ e, Top v (translateX z V) e ∧ A*e = T*d ∧
    jac (face v d (translateX z P)) (face v e (translateX z V)) = 0

theorem constant {c : K} (hc : c ≠ 0) : Follows P A z v d (C c) 0 := by
  rw [Follows,translateX,subst_C]
  refine ⟨_,top_C v hc,by ring,?_⟩
  rw [(isWeightedHomogeneous_C v c).weightedHomogeneousComponent_same,jac_C_right]

theorem Follows.product {c : K} (h : Follows P A z v d V T)
    (k : Follows P A z v d Q B) (r : ℕ) (hc : c ≠ 0) :
    Follows P A z v d (C c*(V^r*Q)) (r*T+B) := by
  obtain ⟨a,ha,ha',hj⟩ := h
  obtain ⟨b,hb,hb',hk⟩ := k
  rw [Follows,map_mul,map_mul,map_pow,show translateX z (C c) = C c from subst_C _ _ _]
  refine ⟨_,((ha.pow r).mul hb).C_mul hc,by linear_combination (r:ℤ)*ha' + hb',?_⟩
  rw [face_C_mul,(ha.pow r).bound.face_mul hb.bound,ha.bound.face_pow,
    jac_C_mul_right,jac_mul_right,jac_pow_right,hj,hk]
  ring

variable [CharZero K]

theorem Vertex.turn (h : Vertex ω P A z v m d) (ha : 0 < A)
    (hv : Top ω V T) (hb : Top ω (jac P V) B) (ht : Tracks ω P A V T)
    (hj : Follows P A z v d (jac P V) B) : Follows P A z v d V T := by
  obtain ⟨n,hn⟩ := top_exists (axis 1) hv.nonzero
  obtain ⟨ht₁,ht₂⟩ := ht (.inl h.after) h.level hn
  obtain ⟨hp,hp'⟩ := horizontal h.level z
  obtain ⟨hq,hq'⟩ := horizontal hn z
  have hc : jac (face (axis 1) m (translateX z P)) (face (axis 1) n (translateX z V)) = 0 := by
    rw [hp',hq',jac_translate,ht₂,map_zero]
  obtain ⟨e,he⟩ := top_exists v hq.nonzero
  obtain ⟨e₀,he₀⟩ := top_exists v hq.ne
  have hl := commuting_extrema hp hq h.high hc ht₁ (interchange h.edge h.meets) he₀
  have hle : T*d ≤ A*e := hl ▸ mul_le_mul_of_nonneg_left (he.subface_le he₀) ha.le
  obtain ⟨b,hb',hj',_⟩ := hj
  rw [← jac_translate] at hb'
  have hg := hb.le (h.original.jac hv.bound)
  have hz : jac (face v d (translateX z P)) (face v e (translateX z V)) = 0 := by
    rw [← h.edge.bound.face_jac he.bound]
    apply hb'.bound.face_zero
    apply lt_of_mul_lt_mul_left _ ha.le
    linear_combination hj' + hle + h.strict + mul_le_mul_of_nonneg_right hg h.pos.le
  obtain ⟨b,hb''⟩ := top_exists (axis 1) he.ne
  have hu := commuting_extrema h.edge he h.pos hz (mul_comm d e) h.meets hb''
  refine ⟨e,he,le_antisymm ?_ hle,hz⟩
  apply le_of_mul_le_mul_right _ h.high
  linear_combination -A*hu + d*ht₁ +
    mul_le_mul_of_nonneg_left (hq.subface_le hb'') (mul_pos ha h.pos).le

end J2.HorizontalStep
