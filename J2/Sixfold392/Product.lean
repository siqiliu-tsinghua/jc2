module

public import J2.Sixfold392.Node

/-! # Reading the two bilinear products on one cell -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def op (square : Bool) (V P Q : Plane K) :=
  if square then C (7:K)*localJac 48 4 (P*Q) V else C (2:K)*localJac 24 28 P Q

theorem op_left (o : Bool) (V P Q R : Plane K) :
    op o V (P+R) Q = op o V P Q + op o V R Q := by
  cases o <;> simp [op,add_mul,localJac,radial] <;> ring

theorem op_right (o : Bool) (V P Q R : Plane K) :
    op o V P (Q+R) = op o V P Q + op o V P R := by
  cases o <;> simp [op,mul_add,localJac,radial] <;> ring

theorem op_system (V R S : Plane K) :
    op false V (V^6+R) S + op true V R R = 2*coupled V R S := by
  have he : localJac 48 4 (R*R) V = 2*R*localJac 24 4 R V := by
    have hm : localJac 4 48 V (R*R) = localJac 4 24 V R * R + R * localJac 4 24 V R :=
      localJac_mul 4 24 24 V R R
    rw [localJac_swap,hm,localJac_swap 4 24]
    ring
  norm_num [op,he,coupled,map_ofNat]
  ring

def shot (o : Bool) (r s : Node) :=
  if o then mark 48 4 (r.bin.join s.bin) ⟨0,1,0⟩ else mark 24 28 r.bin s.bin

theorem shot_ok (o : Bool) (r s : Node) : (shot o r s).Ok := by
  have hr := r.limit
  have hs := s.limit
  cases o <;> apply mark_ok <;> (try simp [Bin.join]) <;> omega

theorem op_line (o : Bool) (f₁ g₁ : Cell → K) (r u : Node) (hv : V ≠ 0) :
    op o V (line f₁ d V r) (line g₁ d V u) =
      C ((if o then 7 else 2)*r.co f₁ d*u.co g₁ d)*(shot o r u).out V := by
  cases o
  · simp only [op,line,shot,Bool.false_eq_true,ite_false]
    rw [localJac_C_mul,localJac_swap,localJac_C_mul,localJac_swap 28 24,
      jac_bin _ _ _ _ hv,map_mul,map_mul]
    ring
  · simp only [op,line,shot,ite_true]
    rw [show ∀ (A B P Q : Plane K), A*P*(B*Q) = A*B*(P*Q) from
        fun _ _ _ _ => by ring,← Bin.val_join,← map_mul,localJac_swap,localJac_C_mul,
      localJac_swap 4 48]
    have he := jac_bin 48 4 (r.bin.join u.bin) ⟨0,1,0⟩ hv
    rw [show Bin.val ⟨0,1,0⟩ V = V by simp [Bin.val]] at he
    rw [he,map_mul,map_mul,map_mul]; ring


end J2.Sixfold392
