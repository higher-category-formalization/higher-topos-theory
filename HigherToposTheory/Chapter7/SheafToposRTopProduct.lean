module

public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter7.SheafToposProducts

import HigherToposTheory.Chapter1.HomotopyLimitRestriction
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import HigherToposTheory.Chapter4.DiscreteHomReplacement
import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
import HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import HigherToposTheory.Chapter7.RTopMappingSpaces
import all HigherToposTheory.Chapter6.CatInfinityStrictLimits
import all HigherToposTheory.Chapter6.FinalInfinityTopos
import all HigherToposTheory.Chapter6.LTopLimits

/-!
# Literal product diagram for `Shv(X; 𝒳)` in `RTop` (HTT Theorem 7.3.3.9)

Upgrades the `Fun_*`-level equivalence of `HigherToposTheory.Chapter7.SheafToposProducts` to an
actual binary product limit diagram (`IsProductDiagram` / `IsLimitDiagram`) in the ∞-category
`ProperGeometricMorphisms.rTop.{u}` of ∞-topoi and geometric morphisms:

* `sheafToposRTopProductCone X h𝒳 hπR`: the binary cone
  `simplicialLeftCone (nerve (Discrete (ULift.{u + 2} Bool))) ⟶ ProperGeometricMorphisms.rTop.{u}`
  with apex `Shv(X; 𝒳)` and legs `Γ : Shv(X; 𝒳) ⟶ 𝒳` (at `false`) and
  `π_* : Shv(X; 𝒳) ⟶ Shv(X)` (at `true`).
* `isProductDiagram_sheafToposRTopProductCone`: `sheafToposRTopProductCone X h𝒳 hπR` is a product
  diagram (`IsProductDiagram`, i.e., `IsLimitDiagram`) in `ProperGeometricMorphisms.rTop.{u}`.
* `sheafToposRTopProductCone_point`, `sheafToposRTopProductCone_diagram_vertices`: exact
  identifications of the cone point and base vertices with `ProperGeometricMorphisms.toposVertex`
  of `Shv(X; 𝒳)`, `𝒳`, and `Shv(X)`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open HigherToposTheory.ProperGeometricMorphisms (rTop toposVertex toSmallQuasicategory)
open HigherToposTheory.PresheafProductTopoi
  (geometricPushforwardPostcomposition geometricPushforwardPostcomposition_ι)
open HigherToposTheory.SheafToposProducts
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory.SheafToposProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Enriched arrows and postcomposition in `rTopSimplicial` -/

section RTopSimplicialHelpers

/-- Object of `rTopSimplicial.{u}` associated to an ∞-topos `X : SSet.{u + 1}`. -/
def rTopSimplicialObj {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} :=
  ⟨toSmallQuasicategory hX, hX⟩

/-- Arrow in `ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}` associated to a geometric morphism
`φ : GeometricMorphism.{u, u + 1} X Y`. -/
def rTopSimplicialHom {X Y : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X Y) :
    rTopSimplicialObj φ.sourceTopos ⟶ rTopSimplicialObj φ.targetTopos :=
  (eHomEquiv SSet.{u + 2}).symm
    (Subcomplex.lift
      (catInfinity.homPointEquiv (toSmallQuasicategory φ.sourceTopos)
        (toSmallQuasicategory φ.targetTopos) φ.pushforward)
      (by
        rintro ⟨n⟩ _ ⟨a, rfl⟩ i
        let src : catInfinitySimplicial.{u + 1} := toSmallQuasicategory φ.sourceTopos
        let tgt : catInfinitySimplicial.{u + 1} := toSmallQuasicategory φ.targetTopos
        have hnat := NatTrans.naturality_apply
          (catInfinity.homPointEquiv src tgt φ.pushforward) i.op a
        change rTopSubcategory.{u}.arrows src tgt
          ((src ⟶[SSet.{u + 2}] tgt).map i.op
            ((catInfinity.homPointEquiv src tgt φ.pushforward).app (op n) a))
        rw [← hnat]
        refine ⟨φ, ?_⟩
        change φ.pushforward = catInfinity.homVertexEquiv src tgt
          ((catInfinity.homPointEquiv src tgt φ.pushforward).app (op ⦋0⦌) PUnit.unit)
        exact (Equiv.apply_symm_apply _ _).symm))

private theorem subcomplex_eqToIso_hom_ι'' {Y : SSet.{u + 2}} {S₁ S₂ : Y.Subcomplex} (h : S₁ = S₂) :
    (Subcomplex.eqToIso h).hom ≫ S₂.ι = S₁.ι := by
  subst h
  exact Category.id_comp _

/-- Inclusion of `rTopHomIso` into `equivalenceCore ((ihom W).obj A)`. -/
private theorem rTopHomIso_hom_comp_coreInclusion (W A : rTopSimplicial.{u}) :
    (rTopHomIso W A).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (funGeometricMorphisms.{u, u + 1} W.val.1 A.val.1).ι) =
      (rTopSubcategory.{u}.hom W.val A.val).ι ≫
        (catInfinity.homIsoULiftEquivalenceCore W.val A.val).hom := by
  have : Mono (subcatHomInclusionCore rTopSubcategory.{u} W.val A.val) :=
    mono_subcatHomInclusionCore _ _ _
  have : Mono (coreInclusionOfProp W.val A.val (geomPushforwardProp W.val.1 A.val.1)) :=
    mono_coreInclusionOfProp _ _ _
  let hRange := range_subcatHomInclusionCore rTopSubcategory.{u} W.val A.val
    (geomPushforwardProp W.val.1 A.val.1) (rTop_arrows_iff_geomPushforwardProp W.val A.val)
  have h1 : inv (Subcomplex.toRange
        (coreInclusionOfProp W.val A.val (geomPushforwardProp W.val.1 A.val.1))) ≫
      coreInclusionOfProp W.val A.val (geomPushforwardProp W.val.1 A.val.1) =
      (Subcomplex.range (coreInclusionOfProp W.val A.val (geomPushforwardProp W.val.1 A.val.1))).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  have h2 : (Subcomplex.eqToIso hRange).hom ≫
      (Subcomplex.range (coreInclusionOfProp W.val A.val (geomPushforwardProp W.val.1 A.val.1))).ι =
      (Subcomplex.range (subcatHomInclusionCore rTopSubcategory.{u} W.val A.val)).ι :=
    subcomplex_eqToIso_hom_ι'' hRange
  change ((Subcomplex.toRange (subcatHomInclusionCore rTopSubcategory.{u} W.val A.val) ≫
      (Subcomplex.eqToIso hRange).hom) ≫
      inv (Subcomplex.toRange (coreInclusionOfProp W.val A.val (geomPushforwardProp W.val.1 A.val.1)))) ≫
      coreInclusionOfProp W.val A.val (geomPushforwardProp W.val.1 A.val.1) = _
  rw [Category.assoc, Category.assoc, h1, h2, Subcomplex.toRange_ι]
  rfl

/-- Postcomposition on `funGeometricMorphisms.{u, u + 1}` induced by a geometric morphism `φ`. -/
private def funGeomPostcomp (W : SSet.{u + 1}) {A B : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B) :
    (funGeometricMorphisms.{u, u + 1} W A : SSet.{u + 1}) ⟶
      (funGeometricMorphisms.{u, u + 1} W B : SSet.{u + 1}) :=
  have := φ.targetTopos.quasicategory_ambient
  Subcomplex.lift ((funGeometricMorphisms.{u, u + 1} W A).ι ≫ (ihom W).map φ.pushforward) (by
    refine range_le_fullSubcategory_of_vertices
      (fun x ↦ ∃ ψ : GeometricMorphism.{u, u + 1} W B,
        ψ.pushforward = functorSimplicialSetVertexEquiv W B (HomotopyCategory.objEquiv x))
      ((funGeometricMorphisms.{u, u + 1} W A).ι ≫ (ihom W).map φ.pushforward) fun v ↦ ?_
    obtain ⟨ψ, hψ⟩ := (mem_fullSubcategory_obj_zero _ v.val).1 v.property
    refine ⟨ψ.comp φ, ?_⟩
    change ψ.pushforward ≫ φ.pushforward =
      functorSimplicialSetVertexEquiv W B (((ihom W).map φ.pushforward).app (op ⦋0⦌) v.val)
    have hv : v.val = functionSpaceVertexEquiv W A ψ.pushforward := by
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, hψ]
      exact (Equiv.symm_apply_apply _ _).symm
    rw [hv, SSet.functionSpaceVertexEquiv_post,
      ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply])

private theorem funGeomPostcomp_ι (W : SSet.{u + 1}) {A B : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B) :
    funGeomPostcomp W φ ≫ (funGeometricMorphisms.{u, u + 1} W B).ι =
      (funGeometricMorphisms.{u, u + 1} W A).ι ≫ (ihom W).map φ.pushforward :=
  Subcomplex.lift_ι _ _

/-- Under `rTopHomIso`, postcomposition in `rTopSimplicial.{u}` by `rTopSimplicialHom φ` is
`uliftFunctor.map (equivalenceCoreMap (funGeomPostcomp W.val.1 φ))`. -/
private theorem rTopHomIso_naturality (W : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
    {A B : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} A B) :
    (enrichedHomFunctor SSet.{u + 2} (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) W).map
        (rTopSimplicialHom φ) ≫
      (rTopHomIso W (rTopSimplicialObj φ.targetTopos)).hom =
      (rTopHomIso W (rTopSimplicialObj φ.sourceTopos)).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (funGeomPostcomp W.val.1 φ)) := by
  have := φ.sourceTopos.quasicategory_ambient
  have := φ.targetTopos.quasicategory_ambient
  let : (funGeometricMorphisms.{u, u + 1} W.val.1 A : SSet.{u + 1}).Quasicategory :=
    quasicategory_funGeometricMorphisms W.val.1 A
  let : (funGeometricMorphisms.{u, u + 1} W.val.1 B : SSet.{u + 1}).Quasicategory :=
    quasicategory_funGeometricMorphisms W.val.1 B
  let m := (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (funGeometricMorphisms.{u, u + 1} W.val.1 B).ι)
  have hm : Mono m := mono_coreInclusionOfProp W.val (toSmallQuasicategory φ.targetTopos)
    (geomPushforwardProp W.val.1 B)
  apply (cancel_mono m).1
  dsimp only [m]
  have hIncB := rTopHomIso_hom_comp_coreInclusion W (rTopSimplicialObj φ.targetTopos)
  have hIncA := rTopHomIso_hom_comp_coreInclusion W (rTopSimplicialObj φ.sourceTopos)
  rw [Category.assoc]
  erw [hIncB]
  let src : catInfinitySimplicial.{u + 1} := toSmallQuasicategory φ.sourceTopos
  let tgt : catInfinitySimplicial.{u + 1} := toSmallQuasicategory φ.targetTopos
  let f₀ : 𝟙_ SSet.{u + 2} ⟶ (src ⟶[SSet.{u + 2}] tgt) :=
    catInfinity.homPointEquiv src tgt φ.pushforward
  have hWhisker :
      (enrichedHomFunctor SSet.{u + 2} (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) W).map
          (rTopSimplicialHom φ) ≫
        (rTopSubcategory.{u}.hom W.val tgt).ι =
      (rTopSubcategory.{u}.hom W.val src).ι ≫
        eHomWhiskerLeft SSet.{u + 2}
          (show ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} from W.val)
          ((eHomEquiv SSet.{u + 2}).symm f₀) := by
    change ((ρ_ _).inv ≫ (_ ◁ eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ)) ≫
        rTopSubcategory.{u}.comp W.val src tgt) ≫
        (rTopSubcategory.{u}.hom W.val tgt).ι = _
    rw [Category.assoc, Category.assoc, rTopSubcategory.{u}.comp_ι,
      ← Category.assoc (_ ◁ _), ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have hLift : eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ≫
        (rTopSubcategory.{u}.hom src tgt).ι = f₀ := by
      dsimp only [rTopSimplicialHom]
      rw [Equiv.apply_symm_apply]
      exact Subcomplex.lift_ι _ _
    rw [hLift]
    change (ρ_ _).inv ≫
        ((rTopSubcategory.{u}.hom W.val src).ι ⊗ₘ f₀) ≫ eComp SSet.{u + 2} W.val src tgt =
      (rTopSubcategory.{u}.hom W.val src).ι ≫
        (ρ_ _).inv ≫ (𝟙 (W.val ⟶[SSet.{u + 2}] src) ⊗ₘ f₀) ≫ eComp SSet.{u + 2} W.val src tgt
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  rw [← Category.assoc]
  erw [hWhisker]
  rw [Category.assoc]
  erw [homIsoULiftEquivalenceCore_naturality (Z := W.val) (C := src) (D := tgt) φ.pushforward]
  rw [← Category.assoc]
  erw [← hIncA]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2

end RTopSimplicialHelpers

/-! ### Section 2: Injective fibrancy of discrete Kan diagrams -/

section DiscreteKanFibrancy

attribute [local instance] kanQuillenModelCategory

/-- Every functor `G : Discrete A ⥤ SSet.{u}` whose values are Kan complexes is injectively
fibrant (in the injective model structure on `Discrete A ⥤ SSet.{u}`). -/
private theorem isInjectivelyFibrant_of_discrete_kan {A : Type u}
    (G : Discrete A ⥤ SSet.{u}) (hG : ∀ a : Discrete A, (G.obj a).KanComplex) :
    IsInjectivelyFibrant G := by
  intro U V i hi
  constructor
  intro f t sq
  have hLift (a : Discrete A) : HasLiftingProperty (i.app a) (terminal.from (G.obj a)) := by
    have : Cofibration (i.app a) := (cofibration_iff _).2 (hi.1 a)
    have : WeakEquivalence (i.app a) := (weakEquivalence_iff _).2 (hi.2 a)
    have : IsFibrant (G.obj a) := (kanQuillen_isFibrant_iff_kanComplex (G.obj a)).2 (hG a)
    infer_instance
  have hObj (a : Discrete A) :
      CommSq.HasLift (CommSq.mk (by
        have h := congrArg (fun η ↦ η.app a) sq.w
        exact h : f.app a ≫ (terminal.from (G.obj a)) = i.app a ≫ t.app a)) :=
    (hLift a).sq_hasLift _
  let lApp (a : Discrete A) : V.obj a ⟶ G.obj a := (hObj a).exists_lift.some.l
  have hlLeft (a : Discrete A) : i.app a ≫ lApp a = f.app a := (hObj a).exists_lift.some.fac_left
  let l : V ⟶ G :=
    { app := lApp
      naturality := by
        intro a b g
        obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom g)
        have hg : g = 𝟙 a := Subsingleton.elim g (𝟙 a)
        subst hg
        simp }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · exact NatTrans.ext (funext fun a ↦ hlLeft a)
  · exact (Functor.isTerminalConst (Discrete A) terminalIsTerminal).hom_ext _ _

/-- Binary product cone in `SSet.{u}` for a `Discrete (ULift.{u} Bool)` diagram: canonical iso
between `limit G` and `G.obj ⟨⟨false⟩⟩ ⊗ G.obj ⟨⟨true⟩⟩`. -/
private def discreteBoolLimitIso (G : Discrete (ULift.{u} Bool) ⥤ SSet.{u}) :
    limit G ≅ G.obj ⟨⟨false⟩⟩ ⊗ G.obj ⟨⟨true⟩⟩ where
  hom := lift (limit.π G ⟨⟨false⟩⟩) (limit.π G ⟨⟨true⟩⟩)
  inv := limit.lift G
    { pt := G.obj ⟨⟨false⟩⟩ ⊗ G.obj ⟨⟨true⟩⟩
      π :=
        { app := fun ⟨⟨b⟩⟩ ↦ match b with
            | false => fst _ _
            | true => snd _ _
          naturality := by
            rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
            obtain rfl : a = b := congrArg ULift.down (Discrete.eq_of_hom f)
            have hf : f = 𝟙 _ := Subsingleton.elim f (𝟙 _)
            subst hf
            simp } }
  hom_inv_id := by
    apply limit.hom_ext
    rintro ⟨⟨false | true⟩⟩ <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp

end DiscreteKanFibrancy

/-! ### Section 3: The binary product diagram in `ProperGeometricMorphisms.rTop.{u}` -/

section RTopProduct

/-- The binary discrete index `Discrete (ULift.{u + 2} Bool)` for binary products in `rTop.{u}`. -/
abbrev RTopBinaryIndex : Type (u + 2) := Discrete (ULift.{u + 2} Bool)

/-- The pair diagram `(𝒳, Shv(X))` in `ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}`. -/
def sheafToposRTopDiagram
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳) :
    RTopBinaryIndex.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} where
  obj := fun ⟨⟨b⟩⟩ ↦ match b with
    | false => rTopSimplicialObj h𝒳
    | true => rTopSimplicialObj (isInfinityTopos_sheavesOfSpace X)
  map := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    obtain rfl : a = b := congrArg ULift.down (Discrete.eq_of_hom f)
    exact 𝟙 _
  map_id := fun ⟨⟨_⟩⟩ ↦ rfl
  map_comp := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ f g
    obtain rfl : a = b := congrArg ULift.down (Discrete.eq_of_hom f)
    obtain rfl : a = c := congrArg ULift.down (Discrete.eq_of_hom g)
    exact (Category.id_comp _).symm

/-- The ordinary binary product cone on `(𝒳, Shv(X))` in `rTopSimplicial.{u}` with apex
`Shv(X; 𝒳)` and legs `Γ : Shv(X; 𝒳) ⟶ 𝒳` and `π_* : Shv(X; 𝒳) ⟶ Shv(X)`. -/
def sheafToposRTopOrdinaryCone
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    Cone (sheafToposRTopDiagram X h𝒳) where
  pt := rTopSimplicialObj (isInfinityTopos_sheavesOfSpace_with_topos X h𝒳)
  π :=
    { app := fun ⟨⟨b⟩⟩ ↦ match b with
        | false => rTopSimplicialHom (sheafGlobalSectionsGeometricMorphism X h𝒳)
        | true => rTopSimplicialHom (sheavesPostcompGeometricMorphism X h𝒳 hπR)
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
        obtain rfl : a = b := congrArg ULift.down (Discrete.eq_of_hom f)
        have hf : f = 𝟙 _ := Subsingleton.elim f (𝟙 _)
        subst hf
        simp [sheafToposRTopDiagram] }

/-- **The binary product cone of HTT Theorem 7.3.3.9 in `ProperGeometricMorphisms.rTop.{u}`.**
Its cone point is `Shv(X; 𝒳)` and its two legs are the geometric morphisms
`Γ : Shv(X; 𝒳) ⟶ 𝒳` (at `false`) and `π_* : Shv(X; 𝒳) ⟶ Shv(X)` (at `true`). -/
def sheafToposRTopProductCone
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    simplicialJoin (Δ[0] : SSet.{u + 2}) (nerve RTopBinaryIndex.{u}) ⟶
      (rTop.{u} : SSet.{u + 2}) :=
  simplicialLeftConeFunctor.map (discreteSimplicialNerveIso RTopBinaryIndex.{u}).hom ≫
    (ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR)).nerve ≫
    rTopNerveIso.{u}.hom

/-- Equivalence core preserves binary products up to canonical isomorphism. -/
private def equivalenceCoreTensorIso (A B : SSet.{u + 1}) [A.Quasicategory] [B.Quasicategory] :
    (equivalenceCore (A ⊗ B) : SSet.{u + 1}) ≅
      (equivalenceCore A : SSet.{u + 1}) ⊗ (equivalenceCore B : SSet.{u + 1}) where
  hom := lift (equivalenceCoreMap (fst A B)) (equivalenceCoreMap (snd A B))
  inv :=
    { app := fun n ↦ ↾fun p ↦
        ⟨(p.1.val, p.2.val), fun θ ↦ by
          obtain ⟨i1⟩ := p.1.property θ
          obtain ⟨i2⟩ := p.2.property θ
          exact ⟨{
            inv := Edge.mk (i1.inv.edge, i2.inv.edge)
              (Prod.ext i1.inv.src_eq i2.inv.src_eq)
              (Prod.ext i1.inv.tgt_eq i2.inv.tgt_eq)
            homInvId :=
              { simplex := (i1.homInvId.simplex, i2.homInvId.simplex)
                d₂ := Prod.ext i1.homInvId.d₂ i2.homInvId.d₂
                d₀ := Prod.ext i1.homInvId.d₀ i2.homInvId.d₀
                d₁ := Prod.ext i1.homInvId.d₁ i2.homInvId.d₁ }
            invHomId :=
              { simplex := (i1.invHomId.simplex, i2.invHomId.simplex)
                d₂ := Prod.ext i1.invHomId.d₂ i2.invHomId.d₂
                d₀ := Prod.ext i1.invHomId.d₀ i2.invHomId.d₀
                d₁ := Prod.ext i1.invHomId.d₁ i2.invHomId.d₁ } }⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by ext n x; rfl
  inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> (ext n x; rfl)

/-- **HTT Theorem 7.3.3.9 (literal product in `RTop`).**
The cone `sheafToposRTopProductCone X h𝒳 hπR` exhibits `Shv(X; 𝒳)` as the product of `𝒳` and
`Shv(X)` in the ∞-category `ProperGeometricMorphisms.rTop.{u}` of ∞-topoi and geometric
morphisms (`IsProductDiagram`, i.e., `IsLimitDiagram`). -/
theorem isProductDiagram_sheafToposRTopProductCone
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    IsProductDiagram (sheafToposRTopProductCone X h𝒳 hπR) := by
  let : ModelCategory SSet.{u + 2} := kanQuillenModelCategory
  unfold IsProductDiagram sheafToposRTopProductCone
  rw [← Category.assoc]
  have h1 : IsLimitDiagram
      ((simplicialLeftConeFunctor.map (discreteSimplicialNerveIso RTopBinaryIndex.{u}).hom ≫
        (ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR)).nerve) ≫
        rTopNerveIso.{u}.hom) ↔
      IsLimitDiagram
        (simplicialLeftConeFunctor.map (discreteSimplicialNerveIso RTopBinaryIndex.{u}).hom ≫
          (ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR)).nerve) := by
    let : ∀ a b : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u},
        (a ⟶[SSet.{u + 2}] b).KanComplex :=
      fun a b ↦ kanComplex_rTopSimplicial_hom a b
    let : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
      SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
    let : (rTop.{u} : SSet.{u + 2}).Quasicategory := ProperGeometricMorphisms.quasicategory_rTop
    exact isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso rTopNerveIso.{u}.hom) _
  rw [h1]
  change IsLimitDiagram
    (simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (discreteSimplicialNerveIso RTopBinaryIndex.{u}).hom) ≫
      (ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR)).nerve)
  rw [(isLimitDiagram_iff_of_iso (discreteSimplicialNerveIso RTopBinaryIndex.{u}) _).symm]
  let : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u + 2} (DiscreteSimplicialIndex RTopBinaryIndex.{u})ᵒᵖ)) :=
    hasTerminal_nativePresheaves _
  rw [StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit
      (ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR))
      (fun x y ↦ kanComplex_discreteSimplicialIndex x y)
      (fun x y ↦ kanComplex_rTopSimplicial_hom x y)]
  rw [DiscreteIndex.exhibitsHomotopyLimit_iff]
  intro W
  let G := sheafToposRTopDiagram X h𝒳 ⋙
    enrichedHomFunctor SSet.{u + 2} (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) W
  have hGKan : ∀ a : RTopBinaryIndex.{u}, (G.obj a).KanComplex := fun a ↦
    kanComplex_rTopSimplicial_hom W ((sheafToposRTopDiagram X h𝒳).obj a)
  let R : InjectiveFibrantReplacement G :=
    { diagram := G
      hom := 𝟙 G
      weakEquivalence := (diagramWeakEquivalences_iff (𝟙 G)).2 fun a ↦ by
        change WeakEquivalence (𝟙 (G.obj a))
        infer_instance
      fibrant := isInjectivelyFibrant_of_discrete_kan G hGKan }
  refine ⟨R, ?_⟩
  -- Show `R.comparison` is a weak equivalence via `discreteBoolLimitIso` and `rTopHomIso`.
  let φ₁ := sheafGlobalSectionsGeometricMorphism X h𝒳
  let φ₂ := sheavesPostcompGeometricMorphism X h𝒳 hπR
  let eLim : limit G ≅ (W ⟶[SSet.{u + 2}] rTopSimplicialObj h𝒳) ⊗
      (W ⟶[SSet.{u + 2}] rTopSimplicialObj (isInfinityTopos_sheavesOfSpace X)) :=
    discreteBoolLimitIso G
  let cW := (enrichedHomFunctor SSet.{u + 2}
    (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) W).mapCone
      (sheafToposRTopOrdinaryCone X h𝒳 hπR)
  have hCompEq : R.comparison cW ≫ eLim.hom =
      lift
        ((enrichedHomFunctor SSet.{u + 2} _ W).map (rTopSimplicialHom φ₁))
        ((enrichedHomFunctor SSet.{u + 2} _ W).map (rTopSimplicialHom φ₂)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc]
      change limit.lift G ((Cone.postcompose (𝟙 G)).obj cW) ≫
          lift (limit.π G ⟨⟨false⟩⟩) (limit.π G ⟨⟨true⟩⟩) ≫ fst _ _ = _
      rw [lift_fst, limit.lift_π]
      exact Category.comp_id _
    · rw [Category.assoc]
      change limit.lift G ((Cone.postcompose (𝟙 G)).obj cW) ≫
          lift (limit.π G ⟨⟨false⟩⟩) (limit.π G ⟨⟨true⟩⟩) ≫ snd _ _ = _
      rw [lift_snd, limit.lift_π]
      exact Category.comp_id _
  -- Conjugate by `rTopHomIso` to `uliftFunctor.map (equivalenceCoreMap (funGeometricMorphismsSheafProductComparison))`.
  have hW : IsInfinityTopos.{u, u + 1} W.val.1 := W.property
  have := h𝒳.quasicategory_ambient
  have := hW.quasicategory_ambient
  let : (sheavesOfSpace X 𝒳 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (funGeometricMorphisms.{u, u + 1} W.val.1 (sheavesOfSpace X 𝒳 : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    quasicategory_funGeometricMorphisms _ _
  let : (funGeometricMorphisms.{u, u + 1} W.val.1 𝒳 : SSet.{u + 1}).Quasicategory :=
    quasicategory_funGeometricMorphisms _ _
  let : (funGeometricMorphisms.{u, u + 1} W.val.1 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    quasicategory_funGeometricMorphisms _ _
  let : ((funGeometricMorphisms.{u, u + 1} W.val.1 𝒳 : SSet.{u + 1}) ⊗
      (funGeometricMorphisms.{u, u + 1} W.val.1 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let cmp := funGeometricMorphismsSheafProductComparison X h𝒳 hW hπR
  have hCmpEq : cmp = lift (funGeomPostcomp W.val.1 φ₁) (funGeomPostcomp W.val.1 φ₂) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (funGeometricMorphisms.{u, u + 1} W.val.1 𝒳).ι).1
      dsimp only [cmp, funGeometricMorphismsSheafProductComparison]
      rw [Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_fst, Category.assoc, lift_fst]
      rw [← Category.assoc (sheafToposProductComparison X h𝒳 hπR W.val.1),
        sheafToposProductComparison, lift_fst,
        funGeometricMorphismsIsoClosedComplement_inv_ι,
        geometricPushforwardPostcomposition_ι, ← Category.assoc,
        funGeometricMorphismsIsoClosedComplement_hom_ι, funGeomPostcomp_ι]
      rfl
    · apply (cancel_mono (funGeometricMorphisms.{u, u + 1} W.val.1
          (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι).1
      dsimp only [cmp, funGeometricMorphismsSheafProductComparison]
      rw [Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_snd, Category.assoc, lift_snd]
      rw [← Category.assoc (sheafToposProductComparison X h𝒳 hπR W.val.1),
        sheafToposProductComparison, lift_snd,
        funGeometricMorphismsIsoClosedComplement_inv_ι,
        geometricPushforwardPostcomposition_ι, ← Category.assoc,
        funGeometricMorphismsIsoClosedComplement_hom_ι, funGeomPostcomp_ι]
      rfl
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let eProd : L.obj (equivalenceCore ((funGeometricMorphisms.{u, u + 1} W.val.1 𝒳 : SSet.{u + 1}) ⊗
      (funGeometricMorphisms.{u, u + 1} W.val.1 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})) : SSet.{u + 1}) ≅
      L.obj (equivalenceCore (funGeometricMorphisms.{u, u + 1} W.val.1 𝒳 : SSet.{u + 1}) : SSet.{u + 1}) ⊗
      L.obj (equivalenceCore (funGeometricMorphisms.{u, u + 1} W.val.1 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) : SSet.{u + 1}) :=
    L.mapIso (equivalenceCoreTensorIso _ _) ≪≫
      { hom := lift (L.map (fst _ _)) (L.map (snd _ _))
        inv := { app := fun _ ↦ ↾fun p ↦ ULift.up (p.1.down, p.2.down), naturality := fun _ _ _ ↦ rfl }
        hom_inv_id := by ext n x; rfl
        inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> (ext n x; rfl) }
  have hConj :
      R.comparison cW ≫ eLim.hom ≫
        ((rTopHomIso W (rTopSimplicialObj h𝒳)).hom ⊗ₘ
          (rTopHomIso W (rTopSimplicialObj (isInfinityTopos_sheavesOfSpace X))).hom) =
      (rTopHomIso W (rTopSimplicialObj (isInfinityTopos_sheavesOfSpace_with_topos X h𝒳))).hom ≫
        L.map (equivalenceCoreMap cmp) ≫ eProd.hom := by
    rw [← Category.assoc, hCompEq]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, rTopHomIso_naturality W φ₁]
      rw [Category.assoc, Category.assoc]
      have hFst : eProd.hom ≫ fst _ _ = L.map (equivalenceCoreMap (fst _ _)) := by
        dsimp only [eProd, Iso.trans_hom, Functor.mapIso_hom, equivalenceCoreTensorIso]
        rw [Category.assoc, lift_fst, ← Functor.map_comp, lift_fst]
      erw [hFst]
      rw [← Functor.map_comp]
      congr 2
      apply (cancel_mono (equivalenceCore _).ι).1
      rw [equivalenceCoreMap_ι, Category.assoc, equivalenceCoreMap_ι, ← Category.assoc,
        equivalenceCoreMap_ι, Category.assoc, hCmpEq, lift_fst]
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, rTopHomIso_naturality W φ₂]
      rw [Category.assoc, Category.assoc]
      have hSnd : eProd.hom ≫ snd _ _ = L.map (equivalenceCoreMap (snd _ _)) := by
        dsimp only [eProd, Iso.trans_hom, Functor.mapIso_hom, equivalenceCoreTensorIso]
        rw [Category.assoc, lift_snd, ← Functor.map_comp, lift_snd]
      erw [hSnd]
      rw [← Functor.map_comp]
      congr 2
      apply (cancel_mono (equivalenceCore _).ι).1
      rw [equivalenceCoreMap_ι, Category.assoc, equivalenceCoreMap_ι, ← Category.assoc,
        equivalenceCoreMap_ι, Category.assoc, hCmpEq, lift_snd]
  have hCoreWeak : simplicialGeometricWeakEquivalences (equivalenceCoreMap cmp) := by
    have hInv : HasSimplicialHomotopyInverse (equivalenceCoreMap cmp) :=
      hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        (categoricalEquivalences_funGeometricMorphismsSheafProductComparison X h𝒳 hW hπR)
    have : (equivalenceCore (funGeometricMorphisms.{u, u + 1} W.val.1
        (sheavesOfSpace X 𝒳 : SSet.{u + 1}) : SSet.{u + 1}) : SSet.{u + 1}).KanComplex :=
      equivalenceCore_kanComplex _
    have : (equivalenceCore ((funGeometricMorphisms.{u, u + 1} W.val.1 𝒳 : SSet.{u + 1}) ⊗
        (funGeometricMorphisms.{u, u + 1} W.val.1
          (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})) : SSet.{u + 1}).KanComplex :=
      equivalenceCore_kanComplex _
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hInv)
  have hLiftWeak : simplicialGeometricWeakEquivalences (L.map (equivalenceCoreMap cmp)) :=
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} _).2 hCoreWeak
  have hRHSWeak : WeakEquivalence
      ((rTopHomIso W (rTopSimplicialObj (isInfinityTopos_sheavesOfSpace_with_topos X h𝒳))).hom ≫
        L.map (equivalenceCoreMap cmp) ≫ eProd.hom) := by
    have : WeakEquivalence (L.map (equivalenceCoreMap cmp)) := by
      rwa [weakEquivalence_iff]
    infer_instance
  rw [← hConj] at hRHSWeak
  exact (weakEquivalence_postcomp_iff (R.comparison cW)
    (eLim.hom ≫ ((rTopHomIso W (rTopSimplicialObj h𝒳)).hom ⊗ₘ
      (rTopHomIso W (rTopSimplicialObj (isInfinityTopos_sheavesOfSpace X))).hom))).1 hRHSWeak

/-- The cone point of `sheafToposRTopProductCone X h𝒳 hπR` is `Shv(X; 𝒳)`. -/
theorem sheafToposRTopProductCone_point
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    SSet.yonedaEquiv
        (simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
          sheafToposRTopProductCone X h𝒳 hπR) =
      toposVertex (isInfinityTopos_sheavesOfSpace_with_topos X h𝒳) := by
  let c := ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR)
  have hapex :
      simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
        sheafToposRTopProductCone X h𝒳 hπR =
      SSet.yonedaEquiv.symm ((simplicialNerveVertexEquiv _).symm c.pt) ≫
        rTopNerveIso.{u}.hom := by
    dsimp only [sheafToposRTopProductCone]
    rw [← Category.assoc, ← Category.assoc, ← simplicialLeftConePoint.naturality,
      CategoryTheory.Functor.const_obj_map]
    exact congrArg (· ≫ rTopNerveIso.{u}.hom)
      ((congrArg (· ≫ c.nerve) (Category.id_comp _)).trans c.nerve_apex)
  apply Subtype.ext
  apply catInfinity.vertexEquiv.{u + 1}.injective
  have hIota : (SSet.yonedaEquiv
        (simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
          sheafToposRTopProductCone X h𝒳 hπR)).val =
      SSet.yonedaEquiv
        (simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) ≫
          sheafToposRTopProductCone X h𝒳 hπR ≫ rTop.{u}.ι) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
  rw [hIota, ← Category.assoc, hapex, Category.assoc, rTopNerveIso_hom_ι, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  have hL : catInfinity.vertexEquiv.{u + 1}
      ((simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv _).symm c.pt)) =
      ProperGeometricMorphisms.toSmallQuasicategory
        (isInfinityTopos_sheavesOfSpace_with_topos X h𝒳) := by
    change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
      ((simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv _).symm c.pt)) = _
    rw [coherentNerveVertexEquiv_naturality, coherentNerveVertexEquiv_eval]
    rfl
  exact hL.trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm

/-- The `false` factor of the base diagram of `sheafToposRTopProductCone X h𝒳 hπR` is `𝒳`, and the
`true` factor is `Shv(X)`. -/
theorem sheafToposRTopProductCone_diagram_vertices
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    (simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
        sheafToposRTopProductCone X h𝒳 hπR).app (op ⦋0⦌) (nerveEquiv.symm ⟨⟨false⟩⟩) =
        toposVertex h𝒳 ∧
      (simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
        sheafToposRTopProductCone X h𝒳 hπR).app (op ⦋0⦌) (nerveEquiv.symm ⟨⟨true⟩⟩) =
        toposVertex (isInfinityTopos_sheavesOfSpace X) := by
  let c := ordinaryStrictCone (sheafToposRTopOrdinaryCone X h𝒳 hπR)
  have hbase :
      simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
        sheafToposRTopProductCone X h𝒳 hπR =
      (discreteSimplicialNerveIso RTopBinaryIndex.{u}).hom ≫
        SimplicialNerve.map (discreteIndexEnriched (sheafToposRTopDiagram X h𝒳)) ≫
        rTopNerveIso.{u}.hom := by
    dsimp only [sheafToposRTopProductCone]
    rw [← Category.assoc, ← Category.assoc, ← simplicialLeftConeDiagram.naturality,
      Category.assoc, Category.assoc]
    exact congrArg ((discreteSimplicialNerveIso RTopBinaryIndex.{u}).hom ≫ · ≫ rTopNerveIso.{u}.hom)
      c.nerve_base
  have hEval : ∀ b : RTopBinaryIndex.{u},
      catInfinity.vertexEquiv.{u + 1}
        (((simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) ≫
          sheafToposRTopProductCone X h𝒳 hπR) ≫ rTop.{u}.ι).app (op ⦋0⦌)
          (nerveEquiv.symm b)) =
      ((sheafToposRTopDiagram X h𝒳).obj b).1 := by
    intro b
    rw [hbase, Category.assoc, Category.assoc, rTopNerveIso_hom_ι, discreteSimplicialNerveIso_hom]
    change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
      ((simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋0⦌)
        ((SimplicialNerve.map (discreteIndexEnriched (sheafToposRTopDiagram X h𝒳))).app (op ⦋0⦌)
          ((nerveToDiscreteSimplicialNerve RTopBinaryIndex.{u}).app (op ⦋0⦌)
            (nerveEquiv.symm b)))) = _
    rw [coherentNerveVertexEquiv_naturality]
    change (rTopSubcategory.{u}.inclusion.obj
      (coherentNerveVertexEquiv rTopSimplicial.{u}
        ((simplicialNerveFunctor.map (X := discreteSimplicialCategory (Cat.of RTopBinaryIndex.{u}))
          (Y := rTopSimplicial.{u})
          (discreteIndexEnriched (sheafToposRTopDiagram X h𝒳))).app (op ⦋0⦌)
            ((nerveToDiscreteSimplicialNerve RTopBinaryIndex.{u}).app (op ⦋0⦌)
              (nerveEquiv.symm b))))) = _
    rw [coherentNerveVertexEquiv_naturality, coherentNerveVertexEquiv_eval]
    rfl
  constructor
  · apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    exact (hEval ⟨⟨false⟩⟩).trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  · apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    exact (hEval ⟨⟨true⟩⟩).trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm

end RTopProduct

end

end HigherToposTheory.SheafToposProducts
