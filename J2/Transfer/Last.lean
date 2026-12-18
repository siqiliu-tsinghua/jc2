module

public import J2.Transfer.Successive
public import J2.Transfer.Cyclic

/-! # Support up to the last possible split of a cyclic group -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {f g j : Polynomial K} {a b l : ℤ} {d k : ℕ}

theorem Layer.lower_vertex (h : Layer a b E P A f) (hb : 0 < b) :
    ∃ m ∈ (face (inward a b) (A-b*E) P).support, m 1 = f.rootMultiplicity 0 := by
  rw [row_order_zero]
  have hc := Polynomial.coeff_natTrailingDegree_ne_zero.mpr (h.ne hb)
  rw [← h.row] at hc ⊢
  exact profile_hit (i := 1) hc

theorem Layer.lower_bound (h : Layer a b E P A f) (hb : 0 < b)
    {m} (hm : m ∈ (face (inward a b) (A-b*E) P).support) :
    f.rootMultiplicity 0 ≤ m 1 := by
  rw [row_order_zero,← h.row]
  exact Polynomial.natTrailingDegree_le_of_ne_zero (profile_mem (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) (neg_ne_zero.mpr hb.ne') hm)

/-- A prescribed lattice prevents a second split of a small remaining group. -/
theorem Grid.layer_gaps (h : Grid P 0 d 0) (k' : Layer a b E P A f)
    (ha : 0 < a) (hb : 0 < b) (hg : a*k < b*d) : Gaps (k+1) f := by
  intro i j hi hj hij
  rw [← k'.row] at hi hj
  obtain ⟨m,hm,rfl⟩ := profile_hit (i := 1) hi
  obtain ⟨n,hn,rfl⟩ := profile_hit (i := 1) hj
  obtain ⟨hm,he⟩ := mem_face_iff.mp hm
  obtain ⟨hn,hf⟩ := mem_face_iff.mp hn
  rw [wt_inward] at he hf
  have ht : b*((m 0:ℤ)-n 0) = a*((n 1:ℤ)-m 1) := by linear_combination hf-he
  have hp : 0 < (m 0:ℤ)-n 0 := by
    apply pos_of_mul_pos_right _ hb.le
    rw [ht]; exact mul_pos ha (by omega)
  have hv := dvd_sub (h m hm) (h n hn)
  simp only [Nat.cast_zero,zero_mul,sub_zero] at hv
  have h₁ := Int.le_of_dvd hp hv
  have h₂ : a*k < a*((n 1:ℤ)-m 1) := by
    rw [← ht]; exact hg.trans_le (mul_le_mul_of_nonneg_left h₁ hb.le)
  have := lt_of_mul_lt_mul_left h₂ ha.le
  omega

namespace Arc

variable {v : Arc K}

theorem Route.last (h : Route P E r v A f) (hl : 0 < l)
    (ht : 0 < v.b*l-v.a) (he : A = (v.b*l-v.a)*f.rootMultiplicity 0)
    (hn : ¬Bound (inward l 1) (v.chart r P) (-(r-v.s*E))) :
    ∃ u : Arc K, ∃ D g, Route P E r u D g ∧ u.s = v.s ∧ u.V = v.V ∧ u.a < u.b*l ∧
      g.natDegree = f.rootMultiplicity 0 ∧ g.rootMultiplicity 0 < g.natDegree := by
  obtain ⟨_,_,k,ha,_⟩ := h.rows
  let S := r-v.s*E
  have hw (m : Exponent) (hm : wt (inward v.a v.b) m = A-v.b*S) :
      v.b*(wt (inward l 1) m+S) = (v.b*l-v.a)*((f.rootMultiplicity 0:ℤ)-m 1) := by
    rw [wt_inward] at hm ⊢
    linear_combination hm + he
  obtain ⟨x,hx,hx'⟩ := k.lower_vertex v.bp
  obtain ⟨hx,hx₀⟩ := mem_face_iff.mp hx
  have hx₁ : wt (inward l 1) x = -S := by
    have := hw x hx₀
    rw [hx',sub_self,mul_zero] at this
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left v.bp.ne')
  have hc : Bound (inward l 1) (face (inward v.a v.b) (A-v.b*S) (v.chart r P)) (-S) := by
    intro m hm
    have hh := k.lower_bound v.bp hm
    have hm' := hw m (mem_face_iff.mp hm).2
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ht.le
      (show (f.rootMultiplicity 0:ℤ)-m 1 ≤ 0 by omega)
    have := nonpos_of_mul_nonpos_right (hm'.trans_le h₁) v.bp
    omega
  obtain ⟨i,j,hi,hj,hb,m,hm,hm'⟩ := k.top.bound.next hc hn
  let u : Arc K := ⟨v.s,i*v.a+j*l,i*v.b+j,v.V,v.z,v.sp,
    add_pos (mul_pos hi v.ap) (mul_pos hj hl),add_pos (mul_pos hi v.bp) hj,v.initial,v.derivative⟩
  have hu : blend (inward v.a v.b) (inward l 1) i j = inward u.a u.b := by
    ext z; fin_cases z <;> simp [blend,u] <;> ring
  have hd : i*(A-v.b*S)+j*(-S) = i*A-u.b*S := by dsimp [u]; ring
  have hm₀ : wt (inward u.a u.b) m = i*A-u.b*S := by
    rw [← hu,← hd]; exact (mem_face_iff.mp hm).2
  have hx₂ : wt (inward u.a u.b) x = i*A-u.b*S := by
    rw [← hu,← hd,wt_blend,hx₀,hx₁]
  change Bound _ _ (i*(A-v.b*S)+j*(-S)) at hb
  rw [hu,hd] at hb
  have hk := top_of_mem hb hx hx₂
  let g := col (face (inward u.a u.b) (i*A-u.b*S) (v.chart r P))
  have hk' : Layer u.a u.b S (v.chart r P) (i*A) g := ⟨hk,rfl⟩
  have ht' : 0 < v.b*u.a-v.a*u.b := by
    dsimp [u]; linear_combination mul_pos hj ht
  have he' : g.natDegree = f.rootMultiplicity 0 := by
    refine le_antisymm (k.turn hk' v.bp u.bp ht').2 ?_
    rw [← hx']
    exact hk.faceCol_order (neg_ne_zero.mpr u.bp.ne') hx hx₂
  have hl' : g.rootMultiplicity 0 < g.natDegree := by
    have hv := hk'.lower_bound u.bp (mem_face_iff.mpr ⟨(mem_face_iff.mp hm).1,hm₀⟩)
    rw [he']
    apply hv.trans_lt
    apply Int.ofNat_lt.mp
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ u.b*l-u.a by
      dsimp [u]; linear_combination mul_nonneg hi.le ht.le)
    change -S < _ at hm'
    rw [wt_inward] at hm₀ hm'
    have hpos := u.bp
    have he₁ : i*A = (u.b*l-u.a)*f.rootMultiplicity 0 := by
      dsimp [u]; linear_combination i*he
    linear_combination u.b*hm' + hm₀ + he₁
  refine ⟨u,i*A,g,h.step (u := u) rfl rfl ht' hk' (mul_pos hi ha)
    ((Nat.zero_le _).trans_lt hl') he' ?_,rfl,rfl,?_,he',hl'⟩
  · rw [he']; dsimp [u]; linear_combination -j*he
  · dsimp [u]; linear_combination mul_pos hi ht

theorem Route.close [CharZero K] [IsAlgClosed K] {p : Polynomial K}
    (h : Route P E r v A p) (hl : 0 < l)
    (ht : 0 < v.b*l-v.a) (he : A = (v.b*l-v.a)*p.rootMultiplicity 0)
    (hg : Grid (v.chart r P) 0 d 0) (hk : 0 < k) (hd : l*k ≤ d)
    (hp : Tall P E c f) (hq : Layer 0 1 F Q F g)
    (hz : z ≠ 0) (hn : (n:ℤ) = E+F-c) (hj : localJac E F P Q = C z*x K^n)
    (ho : ∀ i : ℕ, 0 < i → E ∣ c*i → p.rootMultiplicity 0 < (k+1)*i) :
    Bound (inward l 1) (v.chart r P) (-(r-v.s*E)) := by
  by_contra h'
  obtain ⟨u,D,q,hu,hs,hy,ha,he',hlt⟩ := h.last hl ht he h'
  have hg' : Grid (u.chart r P) 0 d 0 := by simpa only [chart,outer,hs,hy] using hg
  have hw := hu.rows.2.2.1
  have hgap := hg'.layer_gaps hw u.ap u.bp (k := k) (by
    have hk' := Int.natCast_pos.mpr hk
    have hv := u.bp
    linear_combination (k:ℤ)*ha + u.b*hd)
  obtain ⟨y,_,hy',hm⟩ := hgap.order_at_zero (hw.ne u.bp) hlt
  have := ho _ hy' (hu.orders hp hq hz hn hj y)
  omega

end Arc

end J2
