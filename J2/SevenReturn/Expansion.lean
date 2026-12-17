module

public import J2.SevenReturn.Leading
public import J2.Transfer.Arc

/-! # The transformed source forces sixty rows of the square-cube identity -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open MvPolynomial TwinTwelve Residue CommonRow

variable {K : Type*} [Field K] {P Q S T V U R W : Plane K} {J L N a b c d t : K}
    {m n e k i j : ℕ} {f g : Polynomial K}

theorem source_part (J L N a b c : K) :
    ∃ R : Plane K, Bound (dir 1 4) R 15 ∧
      x K*rhs J L N a b c = C N*(x K^8*y K^2)+R := by
  let W := C a+C b*x K+C c*x K^2
  have hx : Bound (dir 1 4) (x K) 1 := bound_x _ _
  have hy : Bound (dir 1 4) (y K) 4 := bound_y _ _
  have hw : Bound (dir 1 4) W 2 :=
    (((bound_C _ _).mono (by decide)).add ((hx.C_mul _).mono (by decide))).add
      ((hx.pow 2).C_mul _)
  refine ⟨x K*(C J+C L*x K)+C N*(x K^2*(C (2:K)*(x K^3*y K*W)+W^2)),?_,?_⟩
  · exact ((hx.mul (((bound_C _ _).mono (by decide)).add (hx.C_mul _))).mono (by decide)).add
      ((((hx.pow 2).mul (((((hx.pow 3).mul hy).mul hw).C_mul _).add
        ((hw.pow 2).mono (by decide)))).C_mul _).mono (by decide))
  rw [map_ofNat]
  unfold W rhs
  ring

theorem normalized [CharZero K] (h : Scaled 1 4 3 P Q J L N a b c) :
    Normalized 2 3 16 60 (rev 32 P) (rev 48 Q) (lead K) := by
  have hc := crest h
  refine ⟨by decide,by decide,by decide,lead_monic.ne_zero,leading_left h.left hc,
    leading_right h.right hc,?_⟩
  have hp : Bound (dir 1 4) P 32 := h.left.upper
  have hq : Bound (dir 1 4) Q 48 := h.right.upper
  have hw : dir 1 4 = inward (-4) (-1) := by funext i; simp [inward]
  rw [hw] at hp hq
  have hh := reindex_inward hp hq 0 0
  have hs : (-1:Plane K)*localJac 0 0 P Q = x K*jac P Q := by
    simp only [localJac,radial,Int.cast_zero,jac]
    ring
  obtain ⟨R,hb,hr⟩ := source_part J L N a b c
  rw [← hw,Int.cast_neg,Int.cast_one,hs,h.source_eq,hr,map_add,reindex_xy,
    hb.reindex_raise (by decide)] at hh
  change localJac 32 48 (rev 32 P) (rev 48 Q) =
    C N*(x K^60*y K^2)+x K^61*rev 15 R at hh
  refine ⟨Polynomial.C N*Polynomial.X^2,by simp [h.nn],C N*y K^2+x K*rev 15 R,?_,by simp⟩
  refine hh.trans ?_
  ring

def adjust (i j : K) (P Q : Plane K) := Q+C i*P+C j

theorem choose [CharZero K] [IsAlgClosed K] (h : Scaled 1 4 3 P Q J L N a b c) :
    ∃ i j s : K, x K^60 ∣ (rev 48 (adjust i j P Q))^2-(rev 32 (P+C s))^3 := by
  obtain ⟨F,g,ef,hg⟩ := (normalized h).select_simple (by decide) (by decide) (by decide) lead_one
  obtain ⟨i,j,s,l,v,he⟩ := ef.weierstrass 16 (rev 32 P) (rev 48 Q)
  rw [he] at hg
  have hp : Bound (dir 1 4) P 32 := h.left.upper
  refine ⟨i,j,s,?_⟩
  have hb : rev 48 (adjust i j P Q) = rev 48 Q+C i*x K^16*rev 32 P+C j*x K^(16*3) := by
    rw [adjust,map_add,map_add,rev,rev,reindex_C_mul,reindex_C,hp.reindex_raise (by decide)]
    rw [mul_assoc (C i)]
    rfl
  have ha : rev 32 (P+C s) = rev 32 P+C s*x K^(16*2) := by
    rw [map_add,rev,reindex_C]; rfl
  rw [hb,ha]
  obtain ⟨T,ht,_⟩ := hg.eq
  have hl := dvd_sub (show x K^60 ∣ _ from Dvd.intro T ht.symm)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide : 60 ≤ 16*6)) (C v))
  rw [add_sub_cancel_right] at hl
  have hu := dvd_sub hl (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow (x K) (by decide : 60 ≤ 16*4)) (C l))
    (rev 32 P+C s*x K^(16*2)))
  rwa [add_sub_cancel_right] at hu

end J2.SevenReturn
