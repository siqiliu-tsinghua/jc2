module

public import J2.Seven360.Cubic.Side

/-! # Switched vanishing on both threefold sides -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


omit [IsAlgClosed K] [CharZero K] in
theorem gap (hp : Bound (mixed 3 1) P (↑(m*3:ℕ)))
    (hp' : Bound (mixed u v) P (↑(m*18:ℕ)))
    (hu : u = v*3+1) (hv : 18 = v*3+b) (a : K) :
    let U := MvPolynomial.C a*reindex (mixed u v) (↑(m*18:ℕ)) 1 P
    Bound (inward 1 1) U (-↑(m*b:ℕ)) ∧
      Cluster.focus 1 1 (m*b) U =
        ramify v (MvPolynomial.C a*reindex (mixed 3 1) (↑(m*3:ℕ)) 1 P) := by
  obtain ⟨h₁,h₂⟩ := hp'.ramified_gap (w := 3) (d := 1) (m := m*b) hp
    (by rw [show 18 = _ from hv]; ring) hu
  refine ⟨by simpa only [Nat.cast_one,one_mul] using h₁.C_mul a,?_⟩
  rw [Cluster.focus,reindex_C_mul,map_mul,ramify_C]
  exact congrArg (MvPolynomial.C a * ·) h₂

theorem input {e : ℕ} (g : Branch P Q H z 72 3 5 e b 3 1 3 2 7)
    (p : PositiveSide P Q L 3 5 72 54 18 e b u v 3 18 c)
    (hu : u = v*3+1) (he : e+3 = 3*b)
    (hs : b = 12 ∧ v = 2 ∧ c = 5 ∧ γ = 9 ∧ d = 2 ∨
      b = 15 ∧ v = 1 ∧ c = 3 ∧ γ = 5 ∧ d = 3) :
    ∃ U V J, Face 3 5 3 2 b U V (GD.unitLeading (col H)) J ∧ Low U V b d := by
  obtain ⟨a,t,J,ha,ht,hf⟩ := Cover.face_coordinates g
  let U := MvPolynomial.C a*reindex (mixed u v) (↑(3*18:ℕ)) 1 P
  let V := MvPolynomial.C t*reindex (mixed u v) (↑(5*18:ℕ)) 1 Q
  obtain ⟨hp,h₁⟩ := gap (m := 3) g.leading_left.bound p.first.bound hu (b := b) (by omega) a
  obtain ⟨hq,h₂⟩ := gap (m := 5) g.leading_right.bound p.second.bound hu (b := b) (by omega) t
  have hJ : Source U V 54 90 c := by
    obtain ⟨j,_,hj⟩ := p.minimal.keller
    refine ⟨a*t*(-(v:K)*j),?_⟩
    have he' : (c:ℤ) = u-(v:ℤ) := by rw [p.source,Nat.cast_sub p.slope.le]
    unfold U V
    rw [localJac_scale,column_source p.first.bound p.second.bound hj,he',Int.cast_natCast,
      ← mul_assoc,← map_mul]
  obtain ⟨_,r,_,hr,_,eq⟩ := p.powers
  have hb : border V = C (t*r)*(col L)^5 := by
    unfold V
    rw [map_mul,border_C,p.second.bound.border_reindex,eq]
    change _*col _ = _
    rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  have hn := C_ne_zero.mpr (mul_ne_zero ht hr)
  have hm := pow_ne_zero 5 p.col_ne
  have ho (z : K) : (border V).rootMultiplicity z = 5*(col L).rootMultiplicity z := by
    rw [hb,rootMultiplicity_mul (mul_ne_zero hn hm),rootMultiplicity_C,zero_add,order_pow p.col_ne]
  refine ⟨_,_,_,hf,SideChart.low (P := U) (Q := V) (v := v) (c := c) (γ := γ)
    ⟨hs,?_,?_,hJ.swap,?_,by rw [ho,p.col_zero],?_,hp,hq,h₁,h₂,hf,simple g (by omega) he⟩⟩
  · exact (Cover.level (γ := γ) (B := 18) (by omega) (by omega)
      p.degrees.left p.first.bound).C_mul a
  · exact (Cover.level (γ := γ) (B := 18) (by omega) (by omega)
      p.degrees.right p.second.bound).C_mul t
  · rw [hb,natDegree_mul hn hm,natDegree_C,zero_add,natDegree_pow,p.col_degree]
  intro z hz
  rw [ho]
  exact Nat.mul_le_mul_left 5 (p.col_order_le hz)

end Cubic

end J2.Seven360
