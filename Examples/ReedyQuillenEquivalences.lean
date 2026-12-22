module

import HigherToposTheory.Chapter1.BisimplicialReedyInjective
import HigherToposTheory.Chapter1.ReedyQuillenEquivalences
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The projective, Reedy and injective models differ

The poset `0 < 1 < 2` has a Reedy structure in which `0 ⟶ 1` is a left map, `1 ⟶ 2` is a
right map and `0 ⟶ 2` is neither. A chain `X₀ ⟶ X₁ ⟶ X₂` of simplicial sets is Reedy
cofibrant exactly when `X₁ ⟶ X₂` is a monomorphism, and `X₀ ⟶ X₁` is a monomorphism too
if the chain is projectively cofibrant. Collapsing two points to one in the
first or in the second step separates the three notions of cofibrancy.

On bisimplicial sets, where the Book constructs the Reedy model structure, both identity
adjunctions are Quillen equivalences.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open HigherToposTheory.ReedyCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.ReedyQuillenEquivalences

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

/-- The arrows of `0 < 1 < 2` whose endpoints satisfy a relation. -/
private def ofRel (r : Fin 3 → Fin 3 → Prop) : MorphismProperty (Fin 3) := fun a b _ ↦ r a b

private theorem lifting_iff {a b x y : Fin 3} (i : a ⟶ b) (p : x ⟶ y) :
    HasUniqueLiftingProperty i p ↔ (a ≤ x → b ≤ y → b ≤ x) := by
  rw [hasUniqueLiftingProperty_iff]
  constructor
  · intro h f g
    obtain ⟨d, _⟩ := h (f := homOfLE f) (g := homOfLE g) ⟨Subsingleton.elim _ _⟩
    exact leOfHom d
  · intro h f g _
    exact ⟨homOfLE (h (leOfHom f) (leOfHom g)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A Reedy structure on `0 < 1 < 2` from two relations with the finite conditions. -/
private def chainReedy (l r : Fin 3 → Fin 3 → Prop) (deg : Fin 3 → ℕ)
    (hfac : ∀ a b, a ≤ b → ∃ c, a ≤ c ∧ c ≤ b ∧ l a c ∧ r c b)
    (hl : ∀ a b, a ≤ b → (l a b ↔ ∀ x y, x ≤ y → r x y → a ≤ x → b ≤ y → b ≤ x))
    (hr : ∀ x y, x ≤ y → (r x y ↔ ∀ a b, a ≤ b → l a b → a ≤ x → b ≤ y → b ≤ x))
    (hdl : ∀ a b, a ≤ b → a ≠ b → l a b → deg b < deg a)
    (hdr : ∀ a b, a ≤ b → a ≠ b → r a b → deg a < deg b) : ReedyCategory (Fin 3) where
  left := ofRel l
  right := ofRel r
  factorizationSystem :=
    { hasFactorization := ⟨fun {a b} f ↦ by
        obtain ⟨c, h₁, h₂, h₃, h₄⟩ := hfac a b (leOfHom f)
        exact ⟨⟨c, homOfLE h₁, homOfLE h₂, Subsingleton.elim _ _, h₃, h₄⟩⟩⟩
      left_iff i := (hl _ _ (leOfHom i)).trans
        ⟨fun h _ _ p hp ↦ (lifting_iff i p).2 (h _ _ (leOfHom p) hp),
          fun h _ _ e hp ↦ (lifting_iff i (homOfLE e)).1 (h _ hp)⟩
      right_iff p := (hr _ _ (leOfHom p)).trans
        ⟨fun h _ _ i hi ↦ (lifting_iff i p).2 (h _ _ (leOfHom i) hi),
          fun h _ _ e hi ↦ (lifting_iff (homOfLE e) p).1 (h _ hi)⟩ }
  iso_eqToHom f _ := ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  wellFounded_step := by
    refine Subrelation.wf (r := InvImage (· < ·) deg) (fun {a b} h ↦ ?_)
      (InvImage.wf deg Nat.lt_wfRel.wf)
    obtain ⟨hne, ⟨f, hf⟩ | ⟨f, hf⟩⟩ := reedyStep_iff.1 h
    · exact hdr _ _ (leOfHom f) hne hf
    · exact hdl _ _ (leOfHom f) hne.symm hf

/-- The mixed structure: `0 ⟶ 1` lowers the degree and `1 ⟶ 2` raises it. -/
private def mixed : ReedyCategory (Fin 3) :=
  chainReedy (fun a b ↦ a = b ∨ a = 0 ∧ b = 1) (fun a b ↦ a = b ∨ a = 1 ∧ b = 2) ![1, 0, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The direct structure: every map is a right map. -/
private def direct : ReedyCategory (Fin 3) :=
  chainReedy (· = ·) (fun _ _ ↦ True) ![0, 1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)

section Latching

variable {G : Fin 3 ⥤ SSet.{0}} {R : ReedyCategory (Fin 3)} {j : Fin 3}

private noncomputable def initialAt (k : Fin 3) : IsInitial ((⊥_ (Fin 3 ⥤ SSet.{0})).obj k) :=
  initialIsInitial.isInitialObj ((evaluation _ _).obj k) _

private noncomputable def initialColimit {K : Type} [SmallCategory K] (D : K ⥤ SSet.{0})
    (h : ∀ k, IsInitial (D.obj k)) : IsInitial (colimit D) :=
  IsInitial.ofUniqueHom
    (fun Z ↦ colimit.desc D ⟨Z, ⟨fun k ↦ (h k).to Z, fun _ _ _ ↦ (h _).hom_ext _ _⟩⟩)
    (fun _ _ ↦ colimit.hom_ext fun k ↦ (h k).hom_ext _ _)

private theorem mono_of_isInitial {X Y : SSet.{0}} (h : IsInitial X) (g : X ⟶ Y) : Mono g := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun x ↦ ?_
  exact ((h.isInitialObj ((evaluation _ _).obj d) _).to PEmpty x).elim

/-- For the map from the initial diagram the relative latching map is the latching map. -/
private theorem cofibration_relativeLatching_iff :
    Cofibration (relativeLatchingMap (initial.to G) R j) ↔ Mono (latchingMap G R j) := by
  let D := rightSieveDiagram (⊥_ (Fin 3 ⥤ SSet.{0})) (R.latchingObjects j)
  have hD : IsInitial (colimit D) := initialColimit D fun k ↦ initialAt k.obj.left.obj
  have : IsIso (latchingMap (⊥_ (Fin 3 ⥤ SSet.{0})) R j) := by
    rw [hD.hom_ext (latchingMap _ R j) (hD.uniqueUpToIso (initialAt j)).hom]
    infer_instance
  have h : pushout.inr (latchingMap (⊥_ (Fin 3 ⥤ SSet.{0})) R j)
      (rightSieveColimitMap (initial.to G) (R.latchingObjects j)) ≫
        relativeLatchingMap (initial.to G) R j = latchingMap G R j := pushout.inr_desc _ _ _
  rw [SSet.modelCategoryQuillen.cofibration_iff, ← h]
  exact (mono_comp_iff_of_isIso _ _).symm

private theorem mono_latchingMap_of_isEmpty (h : ∀ i, i ≤ j → i ≠ j → ¬ ∃ f : i ⟶ j, R.right f) :
    Mono (latchingMap G R j) := by
  have : IsEmpty (R.latchingObjects j).FullSubcategory :=
    ⟨fun a ↦ h _ (leOfHom a.obj.hom.hom) a.property ⟨_, a.obj.hom.property⟩⟩
  have hD : IsInitial (colimit (rightSieveDiagram G (R.latchingObjects j))) :=
    (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _)).toFun (colimit.isColimit _)
  exact mono_of_isInitial hD _

/-- If `i` is the only proper right predecessor of `j`, the latching map is `G i ⟶ G j`. -/
private theorem mono_latchingMap_iff {i : Fin 3} (f : i ⟶ j) (hf : R.right f) (hi : i ≠ j)
    (h : ∀ k (g : k ⟶ j), R.right g → k ≠ j → k = i) :
    Mono (latchingMap G R j) ↔ Mono (G.map f) := by
  let a : (R.latchingObjects j).FullSubcategory :=
    ⟨Over.mk (Y := (⟨i⟩ : WideSubcategory R.right)) ⟨f, hf⟩, hi⟩
  have hid {x y : Fin 3} (e : x = y) (g : x ⟶ y) : R.right g := by
    subst e
    exact Subsingleton.elim (𝟙 x) g ▸ R.right.id_mem x
  let toA (b : (R.latchingObjects j).FullSubcategory) : b ⟶ a :=
    have e : b.obj.left.obj = i := h _ b.obj.hom.hom b.obj.hom.property b.property
    ObjectProperty.homMk (Over.homMk ⟨eqToHom e, hid e _⟩
      (WideSubcategory.hom_ext _ (Subsingleton.elim _ _)))
  have hA : IsTerminal a := IsTerminal.ofUniqueHom toA fun _ _ ↦
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (WideSubcategory.hom_ext _ (Subsingleton.elim _ _)))
  let leg : G.obj i ⟶ colimit (rightSieveDiagram G (R.latchingObjects j)) :=
    colimit.ι (rightSieveDiagram G (R.latchingObjects j)) a
  have : IsIso leg := isIso_ι_of_isTerminal hA (rightSieveDiagram G (R.latchingObjects j))
  have hfac : leg ≫ latchingMap G R j = G.map f := latchingMap_ι G R j a
  rw [← hfac]
  exact (mono_comp_iff_of_isIso _ _).symm

end Latching

section Chains

variable (G : ComposableArrows SSet.{0} 2)

/-- Reedy cofibrancy for the mixed structure only concerns the second step. -/
private theorem reedyCofibrant_iff :
    (∀ j, Cofibration (relativeLatchingMap (initial.to G) mixed j)) ↔ Mono (G.map' 1 2) := by
  have key : Mono (latchingMap G mixed 2) ↔ Mono (G.map' 1 2) :=
    mono_latchingMap_iff (R := mixed) (i := 1) (j := 2) _ (.inr ⟨rfl, rfl⟩) (by decide)
      fun k _ hk hne ↦ (hk.resolve_left hne).1
  refine (forall_congr' fun j ↦ cofibration_relativeLatching_iff).trans
    ⟨fun h ↦ key.1 (h 2), fun h j ↦ ?_⟩
  by_cases hj : j = 2
  · subst hj
    exact key.2 h
  · exact mono_latchingMap_of_isEmpty fun i _ hne ⟨_, hr⟩ ↦
      hr.elim hne fun hr ↦ hj hr.2

/-- Projective cofibrancy concerns the first step too: compare with the direct structure. -/
private theorem mono_of_projective
    (h : projectiveCofibrations (Fin 3) SSet.{0} (initial.to G)) : Mono (G.map' 0 1) :=
  (mono_latchingMap_iff (R := direct) (i := 0) (j := 1) _ trivial (by decide)
    (by intro k g _ hne; have := leOfHom g; omega)).1
      (cofibration_relativeLatching_iff.1
        (direct.cofibration_relativeLatchingMap_of_projective h 1))

private theorem injectiveCofibrant : injectiveCofibrations (Fin 3) SSet.{0} (initial.to G) :=
  (injectiveCofibrations_iff _).2 fun j ↦
    (SSet.modelCategoryQuillen.cofibration_iff _).2 (mono_of_isInitial (initialAt j) _)

/-- Two points collapse to one point. -/
private def collapse :
    (Functor.const _).obj Bool ⟶ (Functor.const SimplexCategoryᵒᵖ).obj PUnit :=
  (Functor.const _).map (↾fun _ ↦ PUnit.unit)

private theorem collapse_not_mono : ¬ Mono (show (_ : SSet.{0}) ⟶ _ from collapse) := by
  intro h
  have h := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 h (.op ⦋0⦌))
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

/-- `2 ⟶ 1 = 1` is Reedy cofibrant and not projectively cofibrant. -/
example : ∃ G : ComposableArrows SSet.{0} 2,
    (∀ j, Cofibration (relativeLatchingMap (initial.to G) mixed j)) ∧
      ¬ projectiveCofibrations (Fin 3) SSet.{0} (initial.to G) :=
  ⟨.mk₂ collapse (𝟙 _), (reedyCofibrant_iff _).2 (inferInstanceAs (Mono (𝟙 _))),
    fun h ↦ collapse_not_mono (mono_of_projective _ h)⟩

/-- `2 = 2 ⟶ 1` is injectively cofibrant and not Reedy cofibrant. -/
example : ∃ G : ComposableArrows SSet.{0} 2,
    injectiveCofibrations (Fin 3) SSet.{0} (initial.to G) ∧
      ¬ ∀ j, Cofibration (relativeLatchingMap (initial.to G) mixed j) :=
  ⟨.mk₂ (𝟙 _) collapse, injectiveCofibrant _,
    fun h ↦ collapse_not_mono ((reedyCofibrant_iff _).1 h)⟩

end Chains

section Bisimplicial

open BisimplicialReedy

/-- The Book's Reedy model structure `M` on bisimplicial sets has the Reedy cofibrations and the
objectwise weak equivalences, and the identities compare it with the projective and the injective
structures. -/
example : ∃ P M N : ModelCategory (SimplicialObject SSet.{0}),
    (letI := P; fibrations (SimplicialObject SSet.{0}) =
      projectiveFibrations SimplexCategoryᵒᵖ SSet.{0}) ∧
    (letI := M; (∀ ⦃X Y : SimplicialObject SSet.{0}⦄ (f : X ⟶ Y),
      Cofibration f ↔ ∀ j, Cofibration (relativeLatchingMap f R j)) ∧
      weakEquivalences (SimplicialObject SSet.{0}) =
        diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{0}) ∧
    (letI := N; fibrations (SimplicialObject SSet.{0}) =
      injectiveFibrations SimplexCategoryᵒᵖ SSet.{0}) ∧
    (∃ q : @IsQuillenAdjunction _ _ _ _ P M _ _ Adjunction.id,
      (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence) ∧
    ∃ q : @IsQuillenAdjunction _ _ _ _ M N _ _ Adjunction.id,
      (@IsQuillenAdjunction.leftDerived _ _ _ _ M N _ _ _ q).IsEquivalence := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : MorphismProperty.IsSmall.{0} SSet.modelCategoryQuillen.I.{0} :=
    MorphismProperty.isSmall_ofHoms _
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨M, _, _, hW, hC, _⟩ := exists_bisimplicialReedyInjectiveModel.{0}
  have hM : letI := M; ∀ ⦃X Y : SimplicialObject SSet.{0}⦄ (f : X ⟶ Y),
      Cofibration f ↔ ∀ j, Cofibration (relativeLatchingMap f R j) := by
    intro X Y f
    simp only [SSet.modelCategoryQuillen.cofibration_iff]
    refine (hC f).trans ⟨fun h j ↦ ?_, fun h ↦ ⟨?_, fun n ↦ h _⟩⟩
    · induction j using Opposite.rec with | _ j
      induction j using SimplexCategory.rec with | _ n
      exact h.2 n
    · exact (mono_iff_literalRelativeLatching_mono f).2 fun n ↦ h _
  have hEnd (x : SimplexCategoryᵒᵖ) (e : x ⟶ x) (he : R.right e) : e = 𝟙 x := by
    have : Epi e.unop := he
    exact Quiver.Hom.unop_inj (SimplexCategory.eq_id_of_epi e.unop)
  obtain ⟨P, N, hP, hN, h⟩ := exists_projective_injective_reedyQuillenEquivalences R hEnd
    SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J hI
    SSet.modelCategoryQuillen.fibrations_eq.symm
  exact ⟨P, M, N, hP.2.2, ⟨hM, hW⟩, hN.2.2, h M ⟨hM, hW⟩⟩

end Bisimplicial

end HigherToposTheory.Examples.ReedyQuillenEquivalences
