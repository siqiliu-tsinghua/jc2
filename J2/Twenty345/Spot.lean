module

public import J2.Twenty345.Ends
public import J2.Twenty345.Matrix

/-! # Simultaneous local readings in powers of the tangent line -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial
open scoped Classical

open Poles Minors Residue Hankel
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {z v : K} {G W : Plane K} {i j : ℕ} {α a : K → K}

def first (f : K[X]) (a : K → K) (z : K) : K :=
  3*a z^2*amplitude f 3 z/4

def second (f : K[X]) (a : K → K) (z : K) : K :=
  -3*a z^3*amplitude f 3 z/8

structure Spot (P Q : Plane K) (f : K[X]) (J : K) (z : K) (u : K) (a : K → K) : Prop where
  ne : a z ≠ 0
  unit : amplitude f 3 z ≠ 0
  source : 128*J = 189*a z^7*amplitude f 3 z^5
  early : ∀ {G W : Plane K} {j i : ℕ} {v : K}, G = Cubic.line z u^j*W → j ≤ 2 →
    Value (center z P) (center z (G*Q)) 6 128 i v → 2*i < 12+3*j → v = 0
  base : ∀ {G : Plane K} {v : K}, Value (center z P) (center z (G*Q)) 6 128 6 v →
    v = (border G).eval z * first f a z
  next : ∀ {G W : Plane K} {v : K}, G = Cubic.line z u^2*W →
    Value (center z P) (center z (G*Q)) 6 128 9 v →
    v = (border W).eval z * second f a z

omit [CharZero K] [IsAlgClosed K] in
private theorem line_test (z u : K) (j : ℕ) (G T : Plane K) :
    ∃ W, test 3 2 z u T (Cubic.line z u^j*G) = x K^(3*j)*W ∧
      border W = C ((border G).eval z)*X^j := by
  have hl : test 3 2 z u T (Cubic.line z u) = x K^3*(y K+x K*T) := by
    simp only [test,Cubic.line,map_sub,map_mul,subst_x,subst_y,subst_C]
    ring
  refine ⟨(y K+x K*T)^j*test 3 2 z u T G,?_,?_⟩
  · rw [map_mul,map_pow,hl,mul_pow,← pow_mul,mul_assoc]
  rw [map_mul,test_border (by decide) (by decide)]
  rw [map_pow,map_add,border_y,map_mul,border_x,zero_mul,add_zero,mul_comm]

omit [IsAlgClosed K] in
theorem Input.spot_at (h : Input P Q R f J) (hz : f.rootMultiplicity z = 3)
    {U V T : Plane K} (path : Shifts 2 3 4 3 (center z P) (center z Q) U V)
    (g : Chart U V 2 3 5 4 3) (t : Tie U V 2 3 3 3 2)
    (w : Carry (center z P) (center z Q) U V u T) :
    ∃ b : K, EndScale (initialCol U 3 2 6) (initialCol V 3 2 9) (amplitude f 3 z) (2*J) b ∧
      ∀ a : K → K, a z = b → Spot P Q f J z u a := by
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hf
  have he := t.endForm g path h.first h.second (h.toData.centered z) hf (d := 1) rfl (by decide) rfl
  have hn : (↑(2:ℕ):K)*J/↑(1:ℕ) ≠ 0 := by norm_num [h.jn]
  obtain ⟨b,hb⟩ := endScale he hF hn
  refine ⟨b,?_,?_⟩
  · rw [amplitude_factor hf]
    simpa using hb
  intro a ha
  subst b
  refine ⟨hb.ne,by rw [amplitude_factor hf];exact hF,?_,?_,?_,?_⟩
  · rw [amplitude_factor hf]
    have hs := hb.source
    norm_num [← mul_assoc] at hs
    exact hs
  · rintro _ W j i v rfl hj hv hi
    obtain ⟨_,hw,_⟩ := line_test z u j W (zoom 3 2 T)
    exact w.early hv (by decide) (by decide : 0 < 3) (by decide : 0 < 2)
      (n := 9) t.first t.second (d := 3*j) ⟨_,hw⟩ (by omega) (by omega)
  · intro G v hv
    obtain ⟨D,hD,hd,hh⟩ := w.leading hv (by decide) (by decide : 0 < 3) (by decide : 0 < 2)
      (n := 9) t.first t.second (d := 0) (by rw [pow_zero,one_mul]) (by decide) (by decide) he.da
    rw [test_border (by decide) (by decide)] at hh
    rw [he.leadA] at hd
    rw [first,amplitude_factor hf]
    exact hb.base he.da hD hd hh
  · rintro _ W v rfl hv
    obtain ⟨_,hw,hw'⟩ := line_test z u 2 W (zoom 3 2 T)
    obtain ⟨D,hD,hd,hh⟩ := w.leading hv (by decide) (by decide : 0 < 3) (by decide : 0 < 2)
      (n := 9) t.first t.second hw (by decide) (by decide) he.da
    rw [hw'] at hh
    rw [he.leadA] at hd
    rw [second,amplitude_factor hf]
    exact hb.next he.da hD hd hh

theorem Input.spot (h : Input P Q R f J) (hz : f.rootMultiplicity z = 3) :
    ∃ u b : K, ∀ a : K → K, a z = b → Spot P Q f J z u a := by
  obtain ⟨U,V,path,g,t⟩ := (h.toData.chart hz (by decide)).forced
    (a := 3) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨u,T,w⟩ := path.carry
  obtain ⟨b,_,hs⟩ := h.spot_at hz path g t w
  exact ⟨u,b,hs⟩

abbrev Spots (P Q : Plane K) (f : K[X]) (J : K) (α a : K → K) :=
  ∀ z ∈ group f 3, Spot P Q f J z (α z) a

theorem Input.spots (h : Input P Q R f J) : ∃ α a, Spots P Q f J α a := by
  have hh (z : K) : ∃ u b : K, ∀ a : K → K, a z = b → z ∈ group f 3 → Spot P Q f J z u a := by
    by_cases hz : z ∈ group f 3
    · obtain ⟨u,b,hb⟩ := h.spot ((mem_group (by decide)).mp hz)
      exact ⟨u,b,fun a ha _ => hb a ha⟩
    exact ⟨0,0,fun _ _ hz' => (hz hz').elim⟩
  choose α a ha using hh
  exact ⟨α,a,fun z hz => ha z a rfl hz⟩

end J2.Twenty345
