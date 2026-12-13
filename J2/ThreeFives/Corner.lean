module

public import J2.ThreeFives.Stage
public import J2.Sixfold.Shift
public import J2.Poles.Forced

/-! # The positive terminal slope and the common threefold frame -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {e r s : ℕ} {z t L d J : K}

def near (z t : K) (P : Plane K) := subst (x K) (shiftY 1 t) (center z P)

structure Corner (P : Plane K) (e : ℕ) (L d z t : K) : Prop extends Side P (e*8) L d where
  vertex : idx 0 (e*16) ∈ P.support
  start : Starts (center z P) (e*5)
  tie : Bound (inward 3 2) (near z t P) (-(↑(e*15:ℕ):ℤ))

structure Frame (P Q : Plane K) (r s : ℕ) (L d z t J : K) : Prop where
  left : Corner P r L d z t
  right : Corner Q s L d z t
  ln : L ≠ 0
  zn : z ≠ 0
  jn : J ≠ 0
  equation : localJac (↑(r*8:ℕ)) (↑(s*8:ℕ)) P Q = MvPolynomial.C J*x K^51

theorem vertex {f : Polynomial K} (h : border P = f^e) (hf : f.Monic) (hd : f.natDegree = 16) :
    idx 0 (e*16) ∈ P.support := by
  rw [MvPolynomial.mem_support_iff,← border_coeff,h,← hd,← natDegree_pow,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero e hf.ne_zero)

theorem corner (hp : Side P (e*8) L d) (hv : idx 0 (e*16) ∈ P.support)
    (hs : Starts (center z P) (e*5))
    (ht : Bound (inward (↑(3:ℕ)) (↑(2:ℕ))) (near z t P) (-((↑(3:ℕ):ℤ)*(e*5:ℕ)))) :
    Corner P e L d z t :=
  ⟨hp,hv,hs,by convert ht using 1; omega⟩

variable [CharZero K] [IsAlgClosed K]

theorem frame (h : Branch P Q H z 56 r s 40 16 8 3 8 5 5) (hrs : r+s = 7) :
    ∃ (U V : Plane K) (L d a t J : K), Frame U V r s L d a t J := by
  obtain ⟨P,Q,R,f,a,J,g⟩ := input h
  obtain ⟨P,Q,R,g,hp⟩ := g.descend (l := 11) (by decide) le_rfl g.table.first
  have G : Stage r s P Q R f a J := ⟨g.toData,g.order,hp,g.hp.grid,g.hq.grid⟩
  obtain ⟨L,d,hL,hp,hq⟩ := G.sides g.hp.bound g.hq.bound
  have H := G.shift L
  have c := H.toFace.chart H.order (by decide)
  have hn : Sieve.children r s 8 5 5 (Sieve.survives r s 5) = false := by
    have := g.left
    have := g.right
    rcases (show r = 2 ∧ s = 5 ∨ r = 3 ∧ s = 4 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      decide +kernel
  obtain ⟨_,_,path,_,tie⟩ := c.forced hn (by decide : Nat.Coprime 3 2) (by rw [hrs])
  obtain ⟨t,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
  exact ⟨_,_,L,d,a,t,J,corner hp (vertex H.first H.monic H.degree) c.first tie.first,
    corner hq (vertex H.second H.monic H.degree) c.second tie.second,hL,g.zn,H.jn,
    by rw [H.equation,hrs]⟩

end J2.ThreeFives
