module

public import J2.Quadratic

/-! # Normalizing the top vertex of a minimal counterexample -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K} {A B r s g : ℕ}

omit [CharZero K] in
theorem leading_subst (hu : IsWeightedHomogeneous ordinary U 1)
    (hv : IsWeightedHomogeneous ordinary V 1)
    (he : (subst U V P).totalDegree = P.totalDegree) :
    leading (subst U V P) = subst U V (leading P) := by
  have hb := (ordinary_bound P).face_subst (w := ordinary) (U := U) (V := V)
    (bound_of_homogeneous hu) (bound_of_homogeneous hv)
  unfold leading
  rw [he,hb,show face ordinary (ordinary 0) U = U from hu.weightedHomogeneousComponent_same,
    show face ordinary (ordinary 1) V = V from hv.weightedHomogeneousComponent_same]

/-- Common monomial leading terms. The smaller exponent B may initially be zero. -/
structure Normal (P Q : Plane K) (r s A B : ℕ) : Prop where
  minimal : MinBad P Q
  data : DegreeData P.totalDegree Q.totalDegree (A+B) r s
  gt : B < A
  left : MonoAt (leading P) (r*A) (r*B)
  right : MonoAt (leading Q) (s*A) (s*B)

theorem normalize_swap (h : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree (A+B) r s)
    (hp : MonoAt (leading P) (r*A) (r*B)) (hq : MonoAt (leading Q) (s*A) (s*B))
    (hne : A ≠ B) :
    ∃ P' Q' : Plane K, ∃ i j, Normal P' Q' r s i j ∧
      P'.totalDegree = P.totalDegree ∧ Q'.totalDegree = Q.totalDegree := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu := isWeightedHomogeneous_X K ordinary 1
    have hv := isWeightedHomogeneous_X K ordinary 0
    obtain ⟨h',e,f⟩ := h.affine Keller.id.swap (bound_of_homogeneous hu)
      (bound_of_homogeneous hv)
    refine ⟨_,_,B,A,⟨h',?_,hlt,?_,?_⟩,e,f⟩
    · rw [e,f,add_comm B A]; exact hd
    · rw [leading_subst hu hv e]; exact hp.swap
    · rw [leading_subst hu hv f]; exact hq.swap
  · exact ⟨P,Q,A,B,⟨h,hd,hgt,hp,hq⟩,rfl,rfl⟩

theorem MinBad.normal [IsAlgClosed K] (h : MinBad P Q) :
    ∃ P' Q' : Plane K, ∃ r s A B, Normal P' Q' r s A B ∧
      P'.totalDegree = P.totalDegree ∧ Q'.totalDegree = Q.totalDegree := by
  obtain ⟨g,r,s,data⟩ := h.data
  obtain ⟨H,c,d,hn,hw,hc,hd,hP,hQ⟩ := h.leading_common data
  have hp : P ≠ 0 := nonzero_of_jac_ne h.keller.swap.jac_ne
  have ha : HasAux ordinary (leading P) :=
    h.keller.aux (top_ordinary hp) (by exact_mod_cast h.keller.pos_left) (by simp [ordinary])
  rw [hP] at ha
  have hr := data.one_lt
  obtain ⟨U,V,i,j,hu,hm,hg,hne⟩ :=
    ordinary_monomial (ha.of_power hn hc (by omega)) hn hw
  obtain ⟨h',e,f⟩ :=
    h.affine hu.keller (bound_of_homogeneous hu.left) (bound_of_homogeneous hu.right)
  have data' : DegreeData (subst U V P).totalDegree (subst U V Q).totalDegree (i+j) r s := by
    rw [e,f,hg]; exact data
  have hp' : MonoAt (leading (subst U V P)) (r*i) (r*j) := by
    rw [leading_subst hu.left hu.right e, hP, map_mul, map_pow, subst_C]
    exact (hm.pow _).C_mul hc
  have hq' : MonoAt (leading (subst U V Q)) (s*i) (s*j) := by
    rw [leading_subst hu.left hu.right f, hQ, map_mul, map_pow, subst_C]
    exact (hm.pow _).C_mul hd
  obtain ⟨P',Q',A,B,hN,he,hf⟩ := normalize_swap h' data' hp' hq' hne
  exact ⟨P',Q',r,s,A,B,hN,he.trans e,hf.trans f⟩

omit [CharZero K] in
theorem MonoAt.leading_degree (h : MonoAt (leading P) A B) : P.totalDegree = A+B := by
  have hh := (mem_face_iff.mp h.mem).2
  rw [wt_ordinary,degree_pair,idx_left,idx_right] at hh
  omega

omit [CharZero K] in
theorem MonoAt.leading_lt (h : MonoAt (leading P) A B) {m : Exponent}
    (hm : m ∈ P.support) (hne : m ≠ idx A B) : m 0 + m 1 < A+B := by
  have hh := degree_mem hm
  rw [degree_pair,h.leading_degree] at hh
  apply lt_of_le_of_ne hh
  intro he
  apply hne
  exact h.eq (mem_face_iff.mpr ⟨hm,by rw [wt_ordinary,degree_pair,he,h.leading_degree]⟩)

end J2
