module

public import J2.Poles.NestedSplit
public import J2.Poles.EqualPair
public import J2.Residue.ScaleZero
public import J2.GD.Five23.Law

/-! # Opposite amplitudes of the two fivefold points -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {f : Polynomial K} {z w v J : K}

theorem five_law (h : Face 2 3 8 4 10 P Q f J) (hz : f.rootMultiplicity z = 5)
    (hf : f = (X-C z)^5*(X-C w)^5)
    (hv : Value (center z P) (center z Q) 10 128 9 v) :
    GD.Five23.Law (v^4*(z-w)^5) J := by
  obtain ⟨A,B,R,t,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (by decide +kernel) (by decide : Nat.Coprime 3 2) rfl (d := 1) rfl
    (by decide) rfl (by decide) hf hv
  rw [eval_pow,eval_sub,eval_X,eval_C,Nat.cast_one,div_one,Nat.cast_ofNat] at t
  exact GD.Five23.law t h.jn hd hr ht

theorem fives (h : Face 2 3 8 4 10 P Q f J)
    (hs : ∀ z, 0 < f.rootMultiplicity z → f.rootMultiplicity z = 5)
    (hv : AtIndex P Q 20 128 9 0) : False := by
  obtain ⟨z,w,hn,hz,hw,hf⟩ := equal_pair h.monic h.degree (by decide) hs
  obtain ⟨v,v',h₁,h₂,he⟩ := hv.split (k := 10) (l := 10) (by decide) (by decide)
    (by decide) one_ne_zero hn (by rw [h.first,hf,mul_pow,← pow_mul,← pow_mul,map_one,one_mul])
  have ha := five_law h hz hf h₁
  have hb := five_law h hw (hf.trans (mul_comm ..)) h₂
  rw [show (w-z)^5 = -(z-w)^5 by ring] at hb
  exact GD.Five23.opposite ha hb h.jn he.symm

theorem ten_integral (h : Chart P Q 2 3 28 6 10) (t : Tie P Q 2 3 10 2 1)
    (u : Cut 2 3 28 6 10 2 1 8 4) (s : Split P Q H 2 3 10 2 1)
    (hs : ∀ z, 0 < (col H).rootMultiplicity z → (col H).rootMultiplicity z = 5)
    (hv : Value P Q 20 512 31 0) : False := by
  obtain ⟨a,b,J,ha,_,hf⟩ := normalized_child h t u s
  have hh := hv.next (by decide) t.ap t.bp t.first t.second (j := 9) (M := 128) rfl (by decide)
  apply fives hf _ (hh.scale_zero ha b)
  intro z
  rw [GD.unit_order (s.col_ne t.bp)]
  exact hs z

end J2.TwoFiftyTwo.LevelTwo
