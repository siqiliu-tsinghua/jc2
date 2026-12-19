module

public import J2.CommonRow.Crossing
public import J2.Residue.Side
public import J2.Cover.Orbit

/-! # Index comparison through a ramified intermediate side -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {f : K[X]} {z α β J : K}
    {r s D n i k c u v a g M B : ℕ}

theorem gap (hp : Bound (mixed u v) P ↑(r*D:ℕ)) (hu : Bound (mixed 4 1) P ↑(r*4:ℕ))
    (hv : u = v*4+a) (hd : D = v*4+a*B) (α : K) :
    let U := MvPolynomial.C α*reindex (mixed u v) ↑(r*D:ℕ) 1 P
    Bound (inward a 1) U (-((a:ℤ)*↑(r*B:ℕ))) ∧
    focus a 1 (r*B) U = ramify v (MvPolynomial.C α*columnAt 4 (r*4) P) := by
  obtain ⟨h₁,h₂⟩ := hp.ramified_gap (d := a) (m := r*B)
    (hu : Bound (mixed ↑(4:ℕ) 1) P ↑(r*4:ℕ))
    (by rw [hd]; ring) hv
  refine ⟨by simpa only [Nat.cast_one,one_mul] using h₁.C_mul α,?_⟩
  rw [focus,reindex_C_mul,map_mul,ramify_C]
  exact congrArg (MvPolynomial.C α * ·) h₂

variable [CharZero K] [IsAlgClosed K]

/-- If a common index reaches the source row, every heavy centre must
terminate directly. Any true split would strictly decrease the ratio. -/
theorem Index.direct (hi : Index r s D ((r+s)*D-c) P Q f ((r+s)*D-c))
    (hz : f.rootMultiplicity z = k) (hh : Chart (center z P) (center z Q) r s D c k) :
    Sieve.gridEnd r s D c 0 1 k = true := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,ht|⟨_,L,sp,hm⟩⟩ := hh.resolve
  · exact h.gridEnd t u ht (grid_one _) (grid_one _)
  have hd := sp.degree t.bp
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root (col L)
    (degree_ne_of_natDegree_ne (n := 0) (hd.trans_ne h.kp.ne'))
  have hp := (rootMultiplicity_pos (sp.col_ne t.bp)).mpr hw
  have hl := lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) (hm w)
  exact (lt_irrefl _ (hi.split hz path h t u sp hp hl).1).elim

/-- Compare a ramified intermediate side with a 4/1 crossing, using the
simple root of the inner column to fix the index. -/
theorem Index.ramified_four
    (hi : Index 3 4 D n (MvPolynomial.C α*reindex (mixed u v) ↑(3*D:ℕ) 1 P)
      (MvPolynomial.C β*reindex (mixed u v) ↑(4*D:ℕ) 1 Q) f i)
    (h : Branch P Q H z g 3 4 M B 4 1 4 3 3)
    (hp : Bound (mixed u v) P ↑(3*D:ℕ)) (hq : Bound (mixed u v) Q ↑(4*D:ℕ))
    (ha : α ≠ 0) (hb : β ≠ 0) (hz : f.rootMultiplicity 0 = B)
    (hv : u = v*4+a) (hd : D = v*4+a*B) (hv' : 0 < v)
    (hn : n+a = 7*(a*B)+25*v) (hr : D*(25*v) < n*(v*4))
    (hj : localJac (↑(3*D:ℕ)) (↑(4*D:ℕ))
      (MvPolynomial.C α*reindex (mixed u v) ↑(3*D:ℕ) 1 P)
      (MvPolynomial.C β*reindex (mixed u v) ↑(4*D:ℕ) 1 Q) = MvPolynomial.C J*x K^n)
    (hj' : J ≠ 0) : i*(v*4) = D*(25*v) := by
  obtain ⟨hp',hu⟩ := gap hp h.leading_left.bound hv hd α
  obtain ⟨hq',hw⟩ := gap hq h.leading_right.bound hv hd β
  obtain ⟨_,_,_,he,hl,⟨p,hp₀,h₁⟩,⟨q,hq₀,h₂⟩,_⟩ := original h ha hb
  have hh : Column 3 4 (v*4) (25*v)
      (ramify v (MvPolynomial.C α*columnAt 4 (3*4) P))
      (ramify v (MvPolynomial.C β*columnAt 4 (4*4) Q)) (col H) := by
    refine ⟨by decide,by omega,by omega,he,hl,⟨p,hp₀,by rw [border_ramify hv',h₁]⟩,
      ⟨q,hq₀,by rw [border_ramify hv',h₂]⟩,J,hj',?_⟩
    have hj₀ := inward_source hp' hq' hj
    rw [← hu,← hw,focus,focus]
    simp only [Nat.cast_one,one_mul,Int.cast_one] at hj₀ ⊢
    convert hj₀ using 3 <;> push_cast <;> ring_nf <;> omega
  rw [← hu,← hw] at hh
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he',ht⟩ := hi.descend (a := a) (b := 1) (c := 1) hz
    (by rw [h₀]; exact .refl) (by decide) (by rw [one_mul,hd,add_comm]) hr (by simpa using hp') (by simpa using hq')
    hh h.col_degree
  obtain ⟨hr₀,hr₁⟩ := Cover.positive_zero h
  rw [GD.unit_order h.col_ne] at hr₀ hr₁
  rwa [ht.last (z := 0) (by rw [show (col H).rootMultiplicity 0 = 1 by omega]; simp)] at he'

end J2.CommonRow
