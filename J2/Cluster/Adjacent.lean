module

public import J2.Cluster.Focus
public import J2.Poles.Adjacent

/-! # Transferring outer orders across a rational slope -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Cluster Poles

variable {K : Type*} [Field K] {P : Plane K} {w : Weight} {A : ℤ}
    {a b m E F c : ℕ}

/-- The column polynomial of any face is unchanged by passing to the
    ramified coordinates of the incoming slope. -/
theorem Top.focus_face (h : Top w P A) (hx : w 0 ≠ 0)
    (ht : Bound (inward a b) P (-((a:ℤ)*m))) (hb : 0 < b) :
    let v := dir (w 0) (b*w 1-a*w 0)
    let D := b*A-a*m*w 0
    Top v (focus a b m P) D ∧ faceCol v D (focus a b m P) = faceCol w A P := by
  let v := dir (w 0) (b*w 1-a*w 0)
  let D := b*A-a*m*w 0
  have hw (d : Exponent) (hd : d ∈ P.support) :
      wt v (idx (-((a:ℤ)*m)-wt (inward a b) d).toNat (d 1)) = b*wt w d-a*m*w 0 := by
    unfold v
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (ht d hd)),
      wt_inward,wt_pair]
    ring
  have hb' : 0 < (b:ℤ) := by exact_mod_cast hb
  have he : faceCol v D (focus a b m P) = faceCol w A P := by
    rw [faceCol,faceCol,focus,P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [D,reindex_monomial,face_monomial,hw _ hd,sub_left_inj,
      mul_right_inj' hb'.ne']
    split
    · simp [monomial_pair]
    · rfl
  refine ⟨⟨?_,?_⟩,he⟩
  · intro t hu
    obtain ⟨d,hd,rfl⟩ := reindex_hit hu
    exact (hw d hd).trans_le (sub_le_sub (mul_le_mul_of_nonneg_left (h.bound d hd) hb'.le) le_rfl)
  · intro hz
    apply h.faceCol_ne hx
    rw [← he,faceCol,hz,map_zero]

/-- Apply the two transfer divisibilities of the child to the old column. -/
theorem Poles.Orders.focus (h : Orders (Cluster.focus a b m P) E F c)
    (ht : Bound (inward a b) P (-((a:ℤ)*m))) (hb : 0 < b)
    (hx : w 0 ≠ 0) (hy : a*w 0 < b*w 1)
    (hd : w 0*E < b*A-a*m*w 0) (hp : Top w P A) (z : K) :
    (E:ℤ) ∣ F*((faceCol w A P).rootMultiplicity z:ℤ) ∧
    (E:ℤ) ∣ c*((faceCol w A P).rootMultiplicity z:ℤ) := by
  obtain ⟨hn,he⟩ := hp.focus_face hx ht hb
  have hh := h (w := dir (w 0) (b*w 1-a*w 0)) (sub_pos.mpr hy) hx hd hn z
  rwa [he] at hh

end J2
