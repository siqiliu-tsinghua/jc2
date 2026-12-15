module

public import J2.UnitGap.Pair
public import J2.Path.Apply
public import J2.Path.SideOrders
public import J2.Cover.Full
public import J2.Residue.Side

/-! # Extracting the two actual charts from the unique intermediate side -/

@[expose] public section
noncomputable section
namespace J2.UnitGap
open Polynomial Residue Poles Cluster Opposite

open scoped Classical

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}

theorem scale {r s D c : ℕ} (h : Chart P Q r s D c k) (ha : a ≠ 0)
    (hb : b ≠ 0) : Chart (MvPolynomial.C a*P) (MvPolynomial.C b*Q) r s D c k := by
  obtain ⟨J,hJ,hj⟩ := h.equation
  refine ⟨h.left,h.right,h.coprime,h.dp,h.heavy,h.bound,h.first.C_mul ha,
    h.second.C_mul hb,a*b*J,by positivity,?_⟩
  rw [localJac_scale,hj,← mul_assoc,← map_mul]

theorem gap {D : ℕ} (hp : Bound (mixed 5 1) P (↑(m*D:ℕ)))
    (hp' : Bound (mixed 6 1) P (↑(m*(D+k):ℕ))) (a : K) :
    let U := MvPolynomial.C a*reindex (mixed 6 1) (↑(m*(D+k):ℕ)) 1 P
    Bound (inward 1 1) U (-(↑(m*k:ℕ):ℤ)) ∧
      focus 1 1 (m*k) U = MvPolynomial.C a*reindex (mixed 5 1) (↑(m*D:ℕ)) 1 P := by
  obtain ⟨h₁,h₂⟩ := Bound.ramified_gap (u := 6) (v := 1) (w := 5) (d := 1) (m := m*k)
    hp' hp (by ring) rfl
  refine ⟨by simpa only [Nat.cast_ofNat,Nat.cast_one,one_mul] using h₁.C_mul a,?_⟩
  rw [focus,reindex_C_mul]
  simpa only [Nat.cast_ofNat,Nat.cast_one,one_mul,ramify,zoom,pow_one,pow_zero,subst_id] using
    congrArg (MvPolynomial.C a * ·) h₂

variable [CharZero K] [IsAlgClosed K]

theorem point {r s g : ℕ} {x y : Sieve.Vertex} {m : List ℕ}
    (h : Transition P Q r s g x y m) (hi : i ∈ m) :
    ∃ (F : Plane K) (l : ℕ) (z : K), PositiveSide P Q F r s g y.M y.B x.M x.B y.u y.v l
      (y.u*y.B-y.v*y.M) (y.u-y.v) ∧ z ≠ 0 ∧ (col F).rootMultiplicity z = i := by
  cases h with
  | @step _ _ _ _ _ M B u v len D c H _ _ side _ _ _ ho =>
    have he : u*B-v*M = D := by
      have := side.weight
      rw [← Nat.cast_mul,← Nat.cast_mul] at this
      omega
    obtain ⟨x,hx,h₁⟩ := ho.orders side.row_ne hi
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq x side.vp'
    have hn : w ≠ 0 := fun hz => hx (by rw [← hw,hz,zero_pow side.vp'.ne'])
    have hv : (row H).comp (X^v) ≠ 0 := by
      rw [← expand_eq_comp_X_pow]
      exact (expand_ne_zero side.vp').mpr side.row_ne
    refine ⟨H,len,w^u,?_,pow_ne_zero _ hn,?_⟩
    · dsimp
      rw [he,← side.source]
      exact side
    rw [← order_comp_pow side.col_ne hn side.up',mixed_projections side.homogeneous,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero D X_ne_zero) hv),
      rootMultiplicity_eq_zero (by rw [IsRoot,eval_X_pow]; exact pow_ne_zero _ hn),
      zero_add,order_comp_pow side.row_ne hn side.vp',hw,h₁]

abbrev Route (P Q H : Plane K) (z : K) (k : ℕ) :=
  Routed P Q H z 2 3 75 15 45 10 5 1 5 4 k ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩

theorem small {A b : ℕ} {path : Sieve.Route}
    (g : Routed P Q H z 2 3 A b 45 10 5 1 5 4 k path) (hk : k = 2 ∨ k = 3) :
    let F := GD.unitLeading (col H)
    F.rootMultiplicity 0 = 1 ∧ (∀ t, F.rootMultiplicity t ≤ 3) ∧
      F.rootMultiplicity (z^5) = k := by
  obtain ⟨L,κ,hp,hz,hc⟩ := g.forward
  have hm : ∀ q ∈ (Sieve.Edge.mk 45 10 5 1 5 4 k).corners 2 3,
      q.2.sum = 9 ∧ ∀ i ∈ q.2, i ≤ 3 := by
    rcases hk with rfl|rfl <;> decide +kernel
  obtain ⟨hs,ht⟩ := hm _ hc
  have hd : L.natDegree = 9 := (masses_total L).symm.trans hs
  have ho := g.toBranch.column_positions hp
  rw [hd] at ho
  refine ⟨ho.order_zero,?_,by rw [ho.order (pow_ne_zero _ g.root_ne),pow_one,hz]⟩
  intro t
  by_cases ha : t = 0
  · rw [ha,ho.order_zero]; decide
  rw [ho.order ha,pow_one]
  by_cases hn : L.rootMultiplicity t = 0
  · omega
  exact ht _ ((masses_mem L).mpr ⟨t,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)

theorem input (g : Route P Q H z k) (hk : k = 2 ∨ k = 3) :
    ∃ U V t J, Pair t (GD.unitLeading (col H)) J U V ∧
      Level (dir 1 1) U 30 ∧ Level (dir 1 1) V 45 := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨L,l,t,s,hn,ht⟩ := point h.head (i := 5) (by simp)
  have he : 15 = 10+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 2 3 90 75 15 45 10 6 1 5 15 5 at s
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  let U := MvPolynomial.C a*reindex (mixed 6 1) 30 1 P
  let V := MvPolynomial.C b*reindex (mixed 6 1) 45 1 Q
  have h₁ := s.chart (b := 1) s.col_ne s.col_zero (by decide)
  have h₂ := s.chart (b := 1) s.col_ne ht (by decide)
  obtain ⟨h₃,h₄⟩ := gap (D := 5) (k := 10) (m := 2) g.leading_left.bound s.first.bound a
  obtain ⟨h₅,h₆⟩ := gap (D := 5) (k := 10) (m := 3) g.leading_right.bound s.second.bound b
  have hg : Pair t (GD.unitLeading (col H)) J U V := by
    refine ⟨hn,?_,?_,?_,h₃,h₅,?_,(small g hk).1⟩
    · simpa only [centerFace,map_zero,add_zero,subst_id,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,show (2:ℤ)*15=30 from rfl,show (3:ℤ)*15=45 from rfl]
        using scale h₁ ha hb
    · simp only [center,U,V,map_mul,subst_C]
      exact scale h₂ ha hb
    · obtain ⟨α,_,hα,_,hp,_⟩ := s.powers
      have hh : border U = C (a*α)*(col L)^2 := by
        unfold U
        erw [map_mul,border_C,s.first.bound.border_reindex,hp]
        change _ * col _ = _
        rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
      rw [hh,natDegree_C_mul (mul_ne_zero ha hα),natDegree_pow,s.col_degree]
    change Face 2 3 5 4 10 (focus 1 1 (2*10) (MvPolynomial.C a*reindex (mixed 6 1)
      (↑(2*15:ℕ)) 1 P)) (focus 1 1 (3*10) (MvPolynomial.C b*reindex (mixed 6 1)
        (↑(3*15:ℕ)) 1 Q)) _ _
    rw [h₄,h₆]
    exact hf
  obtain ⟨W,Z,hh⟩ := hg.reduce ((Cover.level (γ := 7) (B := 15) rfl rfl
    s.degrees.left s.first.bound).C_mul a)
  exact ⟨W,Z,t,J,hh⟩

end J2.UnitGap
