module

public import J2.Fourteen360.Source

/-! # The two radial brackets at the terminal point -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def bracket (b : K) (P Q : Plane K) :=
  x K*localJac 12 20 P Q + C b*localJac 9 15 P Q

def target (b e J : K) := C J*(x K+C b)^6*(y K^2-C e*x K^10)^2

variable {b e : K}

private theorem shifted_source [CharZero K]
    (h : localJac 3 5 M N = C J*x K^6*disc δ^2) (b : K) :
    localJac 3 5 (src b δ M) (src b δ N) - C b*jac (src b δ M) (src b δ N) =
      C J*(x K+C b)^6*(y K^2-C ((δ/2)^2))^2 := by
  let t := subst (x K+C b) (y K+C (δ/2))
  have ht (P : Plane K) : src b δ P = t P := by simp [src,t,center,shift,subst_subst]
  have hs : t (disc δ) = y K^2-C ((δ/2)^2) := by
    have hd : (C δ : Plane K) = C (δ/2)+C (δ/2) := by rw [← map_add,add_halves]
    simp only [t,disc,map_mul,map_sub,subst_y,subst_C,map_pow]
    rw [hd]
    ring
  rw [ht,ht,← hs,show C J*(x K+C b)^6*t (disc δ)^2 = t (C J*x K^6*disc δ^2) by simp [t],← h]
  unfold t localJac radial jac
  simp [pderiv_subst,x,y,map_ofNat]
  ring

private theorem bracket_table (h : Support 3 M) (g : Support 5 N) (b : K) :
    bracket b (terminal 3 M) (terminal 5 N) =
      reindex (dir (-1) 5) 20 1 (localJac 3 5 M N - C b*jac M N) := by
  have hm : Bound (inward (-5) 1) M 9 := h.edge
  have hn : Bound (inward (-5) 1) N 15 := g.edge
  have h₁ : localJac 12 20 (terminal 3 M) (terminal 5 N) =
      reindex (dir (-1) 5) 19 1 (localJac 3 5 M N) := by
    have hh := reindex_inward hm hn 3 5
    simp only [Int.cast_one,one_mul] at hh
    exact hh
  have h₂ : localJac 9 15 (terminal 3 M) (terminal 5 N) =
      - reindex (dir (-1) 5) 20 1 (jac M N) := by
    have hh := reindex_inward hm hn 0 0
    simp only [Int.cast_one,one_mul] at hh
    have hx := bound_x K (dir (-1) 5)
    have ht : reindex (dir (-1) 5) (dir (-1) 5 0) 1 (x K) = 1 := by
      simpa using reindex_xy (dir (-1) 5) (-1) 1 0 (1:K)
    have hj : Bound (dir (-1) 5) (jac M N) 20 := h.edge.jac g.edge
    change localJac 9 15 (terminal 3 M) (terminal 5 N) =
      reindex (dir (-1) 5) (dir (-1) 5 0+20) 1 (localJac 0 0 M N) at hh
    rw [hh,show localJac 0 0 M N = -(x K*jac M N) by simp [localJac,radial,jac]; ring,
      map_neg,hx.reindex_mul hj,ht,one_mul]
  have ht : Bound (dir (-1) 5) (localJac 3 5 M N) 19 := h.edge.localJac g.edge 3 5
  rw [bracket,h₁,h₂,map_sub,reindex_C_mul,ht.reindex_raise (by decide : (19:ℤ) ≤ 20)]
  simp [sub_eq_add_neg]

private theorem final_rhs (b e J : K) :
    reindex (dir (-1) 5) 20 1 (C J*(x K+C b)^6*(y K^2-C e)^2) =
      target b e J := by
  have hx : Bound (dir (-1) 5) (x K+C b) 0 :=
    ((bound_x _ _).mono (by decide)).add (bound_C _ _)
  have hy : Bound (dir (-1) 5) (y K^2-C e) 10 :=
    (((bound_y _ _).pow _).mono (by decide)).sub ((bound_C _ _).mono (by decide))
  have hx' : reindex (dir (-1) 5) 0 1 (x K) = x K := by
    simpa using reindex_xy (dir (-1) 5) 0 1 0 (1:K)
  have hy' : reindex (dir (-1) 5) 10 1 (y K^2) = y K^2 := by
    simpa using reindex_xy (dir (-1) 5) 10 0 2 (1:K)
  rw [show (20:ℤ) = ↑(6:ℕ)*0+↑(2:ℕ)*10 by decide,
    ((hx.pow 6).C_mul J).reindex_mul (hy.pow 2),reindex_C_mul,hx.reindex_pow,hy.reindex_pow,
    map_add,map_sub,hx',hy',reindex_C,reindex_C,target]
  simp

theorem Inverted.target [CharZero K] (h : Inverted 3 P δ A) (g : Inverted 5 Q δ B)
    (hj : localJac 24 40 P Q = C J*x K^61)
    (hp : Support 3 (src b δ (output 3 A))) (hq : Support 5 (src b δ (output 5 B))) :
    bracket b (terminal 3 (src b δ (output 3 A))) (terminal 5 (src b δ (output 5 B))) =
      target b ((δ/2)^2) J := by
  rw [bracket_table hp hq,shifted_source (h.source g hj),final_rhs]

end J2.Fourteen360
