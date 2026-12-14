module

public import J2.Poles.FourCases

/-! # Integral outer faces under a horizontal degree bound -/

@[expose] public section
noncomputable section
namespace J2.Poles.OuterOrders
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P : Plane K} {m E p t γ : ℕ} {w : Weight}
    (h : OuterOrders P m E) (cap : Bound (axis 0) P E)
include h cap

/-- A step of width at most E can hold a nontrivial orbit only at the
integral endpoint, where all nonzero orders are at most E. -/
theorem capped_strip (hp : 0 < p) (hx : 0 < w 0) (hy : 0 < w 1)
    (ha : w 0 ≤ p*w 1) (hv : w 0*E < m*w 1) (hb : Level w P m)
    (hs : Gaps p (faceCol w (m*w 1) P)) :
    MonoRow w P m ∨ (w 0 = p*w 1 ∧
      (faceCol w (m*w 1) P).rootMultiplicity 0 + p*E = m ∧
      ∀ z : K, z ≠ 0 → (faceCol w (m*w 1) P).rootMultiplicity z ≤ E) := by
  let g := faceCol w (m*w 1) P
  have hd : g.natDegree = m := hb.faceCol_degree h.vertex hx hy
  have hh := top_of_mem hb h.vertex (by simp [wt_idx])
  have hn : g ≠ 0 := hh.faceCol_ne hx.ne'
  rcases (order_le_degree g 0).eq_or_lt with he|hl
  · exact .inl (zero_mono hb h.vertex hx hy (he.trans hd))
  obtain ⟨z,_,hz,hr⟩ := hs.order_at_zero hn hl
  have he := Nat.le_of_dvd hz (h.orders hy hx.ne' hv hh z)
  have ht : g.rootMultiplicity 0 + p*E ≤ m := (Nat.add_le_add_left
    (Nat.mul_le_mul_left p he) _).trans (hr.trans_eq hd)
  have hc : g.coeff (g.rootMultiplicity 0) ≠ 0 := by
    rw [row_order_zero]; exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn
  obtain ⟨d,hmem,hy'⟩ := profile_hit (i := 1) hc
  have hw := (mem_face_iff.mp hmem).2
  have hh' := cap d (mem_face_iff.mp hmem).1
  rw [wt_axis] at hh'
  rw [wt_pair,hy'] at hw
  have ht' : (↑(g.rootMultiplicity 0):ℤ)+p*E ≤ m := by exact_mod_cast ht
  have hc' := mul_le_mul_of_nonneg_right hh' hx.le
  have hh'' : (↑(g.rootMultiplicity 0):ℤ)+p*E = m :=
    le_antisymm ht' (le_of_mul_le_mul_right (by
      linear_combination -hw + hc' + (E:ℤ)*ha) hy)
  have heq : g.rootMultiplicity 0+p*E = m := by exact_mod_cast hh''
  right
  refine ⟨le_antisymm ha (le_of_mul_le_mul_left ?_ (Int.natCast_pos.mpr h.ep)),heq,?_⟩
  · linear_combination -hw + hc' + w 1*hh''
  intro a hne
  have ha' := (hs.mass hn hne).trans_eq hd
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left (ha'.trans_eq heq.symm)) hp

theorem capped_jump (hu : (p+1)*E ≤ m) (hp : Level (dir p 1) P m)
    (hmono : MonoRow (dir p 1) P m) : Level (dir (p+1) 1) P m := by
  have hh := (hmono.top (dir (p+1) 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra he
  obtain ⟨u,t,hu',ht,hb,d,hd,hlt⟩ := hp.next hh he
  let v := blend (dir p 1) (dir (p+1) 1) u t
  have hx : v 0 = u*p+t*(p+1) := by simp [v,blend]
  have hy : v 1 = u+t := by simp [v,blend]
  have hv : 0 < v 1 := by omega
  have hv' : p*v 1 < v 0 := by rw [hx,hy]; linear_combination ht
  have hv'' : v 0 < ↑(p+1:ℕ)*v 1 := by
    rw [hx,hy,Nat.cast_add,Nat.cast_one]; linear_combination hu'
  rw [show u*(↑m*dir p 1 1)+t*(↑m*dir (p+1) 1 1) =
      ↑m*v 1 by rw [hy]; simp; ring] at hb hd
  have hc : v 0*E < m*v 1 := by
    have he' : ↑(p+1:ℕ)*(E:ℤ) ≤ m := by exact_mod_cast hu
    have hE := h.ep
    linear_combination (E:ℤ)*hv'' + v 1*he'
  have hf := (h.capped_strip cap (Nat.succ_pos p)
    (lt_of_le_of_lt (by positivity) hv') hv hv''.le hc hb (separated hv hv')).resolve_right
    (fun ⟨he',_⟩ => hv''.ne he')
  rw [hf.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

/-- At integral height ratio, either the last level is reached or an
earlier integral face has exact order at zero and small other roots. -/
theorem capped_face (hγ : 0 < γ) (hm : m = t*E) (hi : Bound (dir 1 γ) P (m*↑γ)) :
    Level (dir t 1) P m ∨
    ∃ p : ℕ, 0 < p ∧ p < t ∧ Level (dir p 1) P m ∧
      (faceCol (dir p 1) m P).rootMultiplicity 0 + p*E = m ∧
      ∀ z : K, z ≠ 0 → (faceCol (dir p 1) m P).rootMultiplicity z ≤ E := by
  refine or_iff_not_imp_right.mpr ?_
  intro hno
  have base : Level (dir (0:ℕ) 1) P m := by
    intro d hd
    have hc := hi d hd
    rw [wt_dir,mul_one] at hc
    simp only [wt_dir,Nat.cast_zero,mul_zero,zero_add,mul_one,dir_one]
    exact le_of_mul_le_mul_right (by omega) (by positivity : (0:ℤ) < γ)
  have levels (p : ℕ) (hu : p ≤ t) : Level (dir p 1) P m := by
    induction p with
    | zero => exact base
    | succ j ih =>
      have hb := ih (by omega)
      rw [Nat.cast_succ]
      apply h.capped_jump cap ((Nat.mul_le_mul_right E hu).trans_eq hm.symm) hb
      by_cases hj : j = 0
      · subst j
        apply monoAt_of_unique (support_nonempty.mp ⟨_,mem_face_iff.mpr
          ⟨h.vertex,by simp [wt_idx]⟩⟩)
        intro d hd
        obtain ⟨hd',he⟩ := mem_face_iff.mp hd
        have hh := hi d hd'
        simp only [wt_dir,Nat.cast_zero,mul_zero,zero_add,mul_one,dir_one] at he
        rw [wt_dir,mul_one,he] at hh
        exact exp_ext (by simp; omega) (by simp; omega)
      have hs : Gaps j (faceCol (dir j 1) (m*dir j 1 1) P) := by
        have ht : (↑(j-1:ℕ):ℤ)*dir j 1 1 < dir j 1 0 := by simp; omega
        simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using
          separated (P := P) (A := m*dir j 1 1) (by simp) ht
      have hv : dir j 1 0 * E < m*dir j 1 1 := by
        simp only [dir_zero,dir_one,mul_one]
        exact_mod_cast (Nat.mul_lt_mul_of_pos_right hu h.ep).trans_eq hm.symm
      apply (h.capped_strip cap (show 0 < j by omega) (by simp; omega)
        (by simp) (by simp) hv hb hs).resolve_right
      rintro ⟨_,ho,ha⟩
      rw [dir_one,mul_one] at ho ha
      exact hno ⟨j,by omega,hu,hb,ho,ha⟩
  exact levels t le_rfl

end J2.Poles.OuterOrders
