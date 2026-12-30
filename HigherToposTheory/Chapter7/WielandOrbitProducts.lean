module

public import HigherToposTheory.Chapter7.WielandProfiniteSite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Products of representable presheaves on Wieland's orbit category

For the orbit category of HTT Warning 7.2.2.31, a pair of maps into the orbits
of levels `m ≥ n` is classified by its first map and a difference in `ZMod (p ^ n)`.
This presents the binary product of representables as a coproduct of orbit
representables, a first step toward a site with finite limits.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)
open scoped MonoidalCategory

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [hp : Fact p.Prime] {m n : ℕ}

/-- The summand labelled by `d` is the graph of the quotient translated by `d`. -/
@[expose] def orbitPairEquiv (h : n ≤ m) (T : WielandObj p) :
    (Σ _ : ZMod (p ^ n), T ⟶ (⟨m⟩ : WielandObj p)) ≃
      (T ⟶ (⟨m⟩ : WielandObj p)) × (T ⟶ (⟨n⟩ : WielandObj p)) where
  toFun := fun ⟨d, f⟩ ↦ (f, f ≫ homOf h d)
  invFun := fun ⟨f, g⟩ ↦ ⟨g.toFun 0 - ZMod.castHom (pow_dvd_pow p h) _ (f.toFun 0), f⟩
  left_inv := by
    rintro ⟨d, f⟩
    simp [comp_toFun]
  right_inv := by
    rintro ⟨f, g⟩
    refine Prod.ext ?_ ?_
    · rfl
    apply hom_ext_zero
    simp [comp_toFun]

/-- Recover the summand of a pair from its values at the zero of the source orbit. -/
@[simp] theorem orbitPairEquiv_symm_apply (h : n ≤ m) {T : WielandObj p}
    (f : T ⟶ (⟨m⟩ : WielandObj p)) (g : T ⟶ (⟨n⟩ : WielandObj p)) :
    (orbitPairEquiv h T).symm (f, g) =
      ⟨g.toFun 0 - ZMod.castHom (pow_dvd_pow p h) _ (f.toFun 0), f⟩ := rfl

/-- The binary product of orbit representables is the coproduct of the explicitly
labelled graphs. The Cartesian tensor here is computed pointwise in types. -/
noncomputable def orbitProductIsCoproduct (h : n ≤ m) :
    IsColimit (Cofan.mk (yoneda.obj (⟨m⟩ : WielandObj p) ⊗ yoneda.obj (⟨n⟩ : WielandObj p))
      (fun d : ZMod (p ^ n) ↦ lift (𝟙 _) (yoneda.map (homOf h d)))) := by
  apply evaluationJointlyReflectsColimits
  intro T
  refine (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_
  apply Nonempty.some
  apply (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
  exact (orbitPairEquiv h T.unop).bijective

/-- The orbit-by-orbit decomposition, as an isomorphism of presheaves. -/
noncomputable def orbitProductIso (h : n ≤ m) :
    (∐ fun _ : ZMod (p ^ n) ↦ yoneda.obj (⟨m⟩ : WielandObj p)) ≅
      yoneda.obj (⟨m⟩ : WielandObj p) ⊗ yoneda.obj (⟨n⟩ : WielandObj p) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (orbitProductIsCoproduct h)

/-- On the summand indexed by `d`, the two projections are the identity and
the quotient map followed by translation by `d`. -/
@[reassoc (attr := simp)]
theorem ι_orbitProductIso_hom (h : n ≤ m) (d : ZMod (p ^ n)) :
    Sigma.ι (fun _ : ZMod (p ^ n) ↦ yoneda.obj (⟨m⟩ : WielandObj p)) d ≫
      (orbitProductIso h).hom = lift (𝟙 _) (yoneda.map (homOf h d)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (orbitProductIsCoproduct (p := p) h) (Discrete.mk d)

/-- Two positive-level orbits have no binary product in the transitive orbit site. -/
theorem not_hasBinaryProduct_orbits (h : n ≤ m) (hn : 0 < n) :
    ¬ HasBinaryProduct (⟨m⟩ : WielandObj p) (⟨n⟩ : WielandObj p) := by
  intro has
  let M : WielandObj p := ⟨m⟩
  let N : WielandObj p := ⟨n⟩
  obtain ⟨⟨d, f⟩, he⟩ := (orbitPairEquiv (p := p) h (M ⨯ N)).surjective
    (prod.fst, prod.snd)
  change (f, f ≫ homOf h d) = (prod.fst, prod.snd) at he
  have hf := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  change f = prod.fst at hf
  change f ≫ homOf h d = prod.snd at hg
  rw [hf] at hg
  have uniqueLabel (c : ZMod (p ^ n)) : c = d := by
    let t : M ⟶ M ⨯ N := prod.lift (𝟙 M) (show M ⟶ N from homOf h c)
    have h₁ : t ≫ prod.fst = 𝟙 M := prod.lift_fst _ _
    have h₂ : t ≫ prod.snd = homOf h c := prod.lift_snd _ _
    have eq : homOf (p := p) h c = homOf h d := by
      rw [← h₂, ← hg, ← Category.assoc, h₁, Category.id_comp]
    simpa only [homOf_zero] using congrArg (fun k ↦ k.toFun 0) eq
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (Nat.ne_of_gt hn) hp.out.one_lt⟩
  exact zero_ne_one ((uniqueLabel 0).trans (uniqueLabel 1).symm)

end HigherToposTheory.WielandProfiniteSite
