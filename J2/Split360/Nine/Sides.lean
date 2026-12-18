module

public import J2.Split360.Nine.Valuations

/-! # One prefix aligning both heavy factors -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
variable {D' : Plane K} [CharZero K]

variable [IsAlgClosed K]

theorem Anchor.slope (h : Anchor (translateX z F) U V a t J r s)
    (hf : MonicY F 36) (he : f.eval z=t*a) :
    ∃ Q c, Slope (translateY f F) Q z (t*a) c := by
  let φ := f.comp (X+C z)
  have hp : φ.eval 0=t*a := by simp [φ,eval_comp,he]
  obtain ⟨H,B,g⟩ := h.split
  obtain ⟨Q,c,hq,ha⟩ := g.angle h hp
  have hh : Heavy (translateY φ H) Q c := ⟨move_monic g.heavy φ,ha,hq⟩
  have hv := g.light_shape h
  have h₁ := light_term hv g.light (by decide : 0<6) (k:=1) rfl (by decide) φ
  have h₂ := light_term hv g.light (by decide : 0<3) (k:=2) rfl (by decide) φ
  rw [hp] at h₁ h₂
  refine ⟨Q,c,Near.slope ⟨move_monic hf f,hh,h₁,h₂,?_,mul_ne_zero h.second h.first⟩⟩
  rw [translate_move,mul_comm (translateY φ B),← map_mul]
  exact move_pad g.precision φ

structure Sides (G U V : Plane K) (b u v a c : K) : Prop where
  nz : b ≠ 0
  monic : MonicY G 36
  degree : Bound (dir 1 1) G ↑(36:ℕ)
  left : Slope G U 0 u a
  right : Slope G V b v c

theorem Board.sides (h : Board P Q T b u v J) (hn : Normalized P b u F)
    (ht : Light.Deep 6 216 (translateY p (atInfinity 216 P))) :
    ∃ f U V e w a c, Prefix b p f ∧ Sides (translateY f F) U V b e w a c := by
  obtain ⟨_,_,a₀,t₀,_,_,_,h₀⟩ := h.anchor hn (z:=0) (.inl rfl)
  obtain ⟨_,_,a₁,t₁,_,_,_,h₁⟩ := h.anchor hn (z:=b) (.inr rfl)
  obtain ⟨f,hf,he,hw⟩ := makePrefix h.left p (t₀*a₀) (t₁*a₁)
  obtain ⟨U,a,hu⟩ := h₀.slope hn.monic he
  obtain ⟨V,c,hv⟩ := h₁.slope hn.monic hw
  have hd := (chart_normalized hn (total_bound h.horizontal.data.left) hf ht).1
  exact ⟨f,U,V,_,_,a,c,hf,h.left,move_monic hn.monic f,hd,hu,hv⟩

end J2.Split360.Nine
