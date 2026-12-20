module

public import J2.FourHundred.Nineteen
public import J2.Orbit363.Return
public import J2.Poles.Translate

/-! # Three moments at a sixteenfold centre with a freely chosen simple origin -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open TripleSixteen
open scoped Classical

private theorem reject (t : FourHundred.Sixteen.Step P Q R f g J u a b)
    (hz : g.rootMultiplicity 0 = 1) (ht : ∃ z, g.rootMultiplicity z = 3) : False := by
  obtain ⟨w,hm,hv⟩ := zero_moments t.child t.orders (fun _ => t.test)
  obtain ⟨z,ht⟩ := ht
  obtain ⟨n,A,B,L,T,c,hn,hs⟩ := collect t.child t.orders hm hv
    ⟨z,(mem_group (by decide)).mpr ht⟩ hz
  obtain ⟨R,hR,A,H,L,D,T,J,s,hv,hm,hd,he⟩ := hs.reduce
  rcases hn with rfl|rfl
  · exact Four.impossible s hv hm (by omega) he
  rcases (by omega : T.natDegree = 0 ∨ T.natDegree = 1) with ht|ht
  · exact Five.impossible s hv hm ht he
  exact Linear.impossible s hv hm ht he

theorem integer (t : FourHundred.Sixteen.Step P Q R f g J u a b)
    (hs : ∃ z, g.rootMultiplicity z = 1) (ht : ∃ z, g.rootMultiplicity z = 3) : False := by
  obtain ⟨z,hs⟩ := hs
  obtain ⟨v,ht⟩ := ht
  obtain ⟨hp,he⟩ := Orbit363.shift_focus (k := 1) (m := 48) t.first z 0
  obtain ⟨hq,hf⟩ := Orbit363.shift_focus (k := 1) (m := 64) t.second z 0
  have hd : ∀ x : K, (g.comp (X+C z)).rootMultiplicity x = g.rootMultiplicity (x+z) := by
    intro x
    rw [order_comp t.child.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C]
  refine reject (g := g.comp (X+C z)) (u := u) (a := a) (b := b)
    ⟨t.data.shear (by decide : 0 < 1) (by decide) z,t.main,t.other,hp,hq,t.left,t.right,?_,?_⟩
    (by rw [hd,zero_add,hs]) ⟨v-z,by rw [hd,sub_add_cancel,ht]⟩
  · rw [he,hf]
    simpa only [center,shiftY,pow_zero,mul_one,map_mul,subst_C] using t.child.translate z
  intro x hx
  rw [hd] at hx ⊢
  exact t.orders _ hx

end J2.Sixteen400
