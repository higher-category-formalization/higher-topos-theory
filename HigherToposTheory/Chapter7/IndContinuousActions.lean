module

public import HigherToposTheory.Chapter7.CompactContinuousProbes
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# The ordinary Ind presentation of continuous discrete G-sets (HTT Remark 7.1.6.14)

For the ordinary continuous-discrete action layer of
[HTT Remark 7.1.6.14, IAS April 2017, printed p. 716](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734),
let `G` be a compact topological group, `CAct G` the category of continuous discrete `G`-sets,
and `FinAct G` its full subcategory of finite continuous discrete `G`-sets. We prove:

1. **Ordinary Ind essential image and equivalence (`FinAct G`)**:
   Restricted Yoneda `probes G : CAct G ⥤ PSh G` identifies `CAct G` with the full subcategory
   of presheaves on `FinAct G` admitting a small filtered colimit presentation by Yoneda
   representables (`essImage_iff`, `equivalence`), with explicit colimit realization
   `realizationIso` commuting with every specified generator map (`realization_on_generator`,
   `realization_on_element`).
2. **Stock Mathlib `Ind` adapter**:
   `filteredRepresentables G` agrees with Mathlib's `CategoryTheory.Limits.IsIndObject`
   (`filteredRepresentables_iff_isIndObject`), yielding an equivalence
   `stockIndEquivalence : CAct G ≌ Ind (FinAct G)` together with a natural isomorphism
   `stockIndEquivalence.functor ⋙ Ind.inclusion (FinAct G) ≅ probes G`
   (`stockIndEquivalence_compInclusion`).
3. **Small finitely cocomplete model and left-exact presheaf equivalence**:
   Without assuming compactness of `G`, `SmallFinAct G : Type u` is a genuinely small
   (`SmallCategory`), finitely cocomplete (`HasFiniteColimits (SmallFinAct G)`) model equivalent
   to `FinAct G` (`smallFinActEquivalence`). For compact `G`, transporting `probes G` along
   `smallFinActEquivalence` yields:
   - `smallIndEquivalence : CAct G ≌ Ind (SmallFinAct G)` with
     `smallIndEquivalence.functor ⋙ Ind.inclusion (SmallFinAct G) ≅ smallProbes G`,
   - `leftExactEquivalence : CAct G ≌ LeftExactFunctor (SmallFinAct G)ᵒᵖ (Type u)`, and
   - `smallProbes_essImage_iff_preservesFiniteLimits`: a presheaf on `SmallFinAct G` lies in
     the essential image of `smallProbes G` if and only if it preserves finite limits.

## Scope

This covers the ordinary 1-categorical continuous-discrete `G`-set layer of HTT Remark 7.1.6.14.
It does **not** prove the 1-localic ∞-topos identification `S_{/BG} ≃ Shv(B_cont G)` or homotopy
fixed-point descent.

## Attribution

- Core Ind essential image (`finiteYonedaComparison`, `probeMapIsColimit`,
  `canonicalPresentation`, `filteredRepresentables`, `realizationIso`,
  `realization_on_generator`, `essImage_iff`, `equivalence`) adapted from `@Yonoha` in
  [Hub #3834#issuecomment-7981055240](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-7981055240).
- Generator element comparison (`realization_on_element`) adapted from `@Yonoha` in
  [Hub #3834#issuecomment-7981239354](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-7981239354).
- Stock Mathlib `Ind` adapter (`filteredRepresentablesOf`, `filteredRepresentables_iff_isIndObject`,
  `extend_presentation_generator`, `propertyEquivOfIff`, `propertyEquivOfIff_inclusion`,
  `inverseIndEquivalenceCompInclusion`, `realizationEquivalenceToInd`,
  `realizationEquivalenceToInd_compInclusion`, `stockIndEquivalence`,
  `stockIndEquivalence_compInclusion`) adapted from `@Yonoha` in
  [Hub #3834#issuecomment-8044159974](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-8044159974).
- Small finitely cocomplete model (`FinActCode`, `SmallFinAct`, `smallFinActEquivalence`,
  `hasFiniteColimits_finAct`, `hasFiniteColimits_smallFinAct`, `smallIndEquivalence`,
  `leftExactEquivalence`) formalized following `@Yonoha`'s source proof in
  [Hub #3834#issuecomment-8044349649](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-8044349649).
-/

@[expose] public section

open CategoryTheory Limits CategoryTheory.Functor

universe u v w z

namespace HigherToposTheory.IndContinuousActions

open FiniteInvariantStages CompactContinuousProbes

/-! ### Generic adapter to Mathlib's hom-shrunken `Ind` category -/

section GenericIndAdapter

variable {C : Type u} [Category.{v} C]

/-- The cocone-and-specified-target-iso Ind predicate, with independent object and hom
universes. -/
def filteredRepresentablesOf (C : Type u) [Category.{v} C] : ObjectProperty (Cᵒᵖ ⥤ Type v) :=
  fun P ↦ ∃ (I : Type v) (_ : SmallCategory I) (_ : IsFiltered I)
    (F : I ⥤ C) (c : Cocone (F ⋙ yoneda)),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ P)

theorem filteredRepresentablesOf_iff_isIndObject (P : Cᵒᵖ ⥤ Type v) :
    filteredRepresentablesOf C P ↔ IsIndObject P := by
  constructor
  · rintro ⟨I, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩
    exact IsIndObject.mk ((IndObjectPresentation.ofCocone c hc).extend e.hom)
  · rintro ⟨⟨p⟩⟩
    exact ⟨p.I, inferInstance, inferInstance, p.F, p.cocone,
      ⟨p.coconeIsColimit⟩, ⟨Iso.refl _⟩⟩

/-- Extending a presentation along an isomorphism transports the actual generator leg by
postcomposition. -/
theorem extend_presentation_generator {A B : Cᵒᵖ ⥤ Type v}
    (p : IndObjectPresentation A) (e : A ≅ B) (j : p.I) :
    (p.extend e.hom).cocone.ι.app j = p.cocone.ι.app j ≫ e.hom := rfl

/-- Two pointwise equivalent object properties induce an equivalence of full subcategories. -/
noncomputable def propertyEquivOfIff {D : Type w} [Category.{z} D]
    (P Q : ObjectProperty D) (h : ∀ X, P X ↔ Q X) :
    P.FullSubcategory ≌ Q.FullSubcategory := by
  let hPQ : P ≤ Q := fun X ↦ (h X).1
  letI : (ObjectProperty.ιOfLE hPQ).IsEquivalence :=
    (ObjectProperty.isEquivalence_ιOfLE_iff hPQ).2
      (fun X hX ↦ P.le_isoClosure X ((h X).2 hX))
  exact (ObjectProperty.ιOfLE hPQ).asEquivalence

/-- The equivalence `propertyEquivOfIff` commutes with the full subcategory inclusions. -/
noncomputable def propertyEquivOfIff_inclusion {D : Type w} [Category.{z} D]
    (P Q : ObjectProperty D) (h : ∀ X, P X ↔ Q X) :
    (propertyEquivOfIff P Q h).functor ⋙ Q.ι ≅ P.ι :=
  ObjectProperty.ιOfLECompιIso (fun X ↦ (h X).1)

/-- The inverse of `Ind.equivalence C` followed by `Ind.inclusion C` is naturally isomorphic to
the full subcategory inclusion of `IsIndObject`. -/
noncomputable def inverseIndEquivalenceCompInclusion :
    (Ind.equivalence C).inverse ⋙ Ind.inclusion C ≅
      (ObjectProperty.ι (IsIndObject (C := C))) :=
  (Functor.associator (Ind.equivalence C).inverse (Ind.equivalence C).functor
    (ObjectProperty.ι (IsIndObject (C := C)))).symm ≪≫
  isoWhiskerRight (Ind.equivalence C).counitIso (ObjectProperty.ι (IsIndObject (C := C))) ≪≫
  Functor.leftUnitor _

/-- Any fully faithful realization functor whose essential image is `filteredRepresentablesOf C`
identifies its source category with Mathlib's hom-shrunken `Ind C`. -/
noncomputable def realizationEquivalenceToInd {D : Type w} [Category.{z} D]
    (F : D ⥤ Cᵒᵖ ⥤ Type v) [F.Full] [F.Faithful]
    (h : ∀ P, F.essImage P ↔ filteredRepresentablesOf C P) :
    D ≌ Ind C :=
  (F.toEssImage.asEquivalence.trans
    (propertyEquivOfIff F.essImage (IsIndObject (C := C))
      (fun P ↦ (h P).trans (filteredRepresentablesOf_iff_isIndObject P)))).trans
    (Ind.equivalence C).symm

/-- The equivalence `realizationEquivalenceToInd` commutes with `Ind.inclusion C` up to a
specified natural isomorphism to `F`. -/
noncomputable def realizationEquivalenceToInd_compInclusion
    {D : Type w} [Category.{z} D]
    (F : D ⥤ Cᵒᵖ ⥤ Type v) [F.Full] [F.Faithful]
    (h : ∀ P, F.essImage P ↔ filteredRepresentablesOf C P) :
    (realizationEquivalenceToInd F h).functor ⋙ Ind.inclusion C ≅ F := by
  let Q : ObjectProperty (Cᵒᵖ ⥤ Type v) := IsIndObject
  let ep := propertyEquivOfIff F.essImage Q
    (fun P ↦ (h P).trans (filteredRepresentablesOf_iff_isIndObject P))
  change ((F.toEssImage ⋙ ep.functor) ⋙ (Ind.equivalence C).inverse) ⋙
      Ind.inclusion C ≅ F
  exact Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (F.toEssImage ⋙ ep.functor) inverseIndEquivalenceCompInclusion ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F.toEssImage (propertyEquivOfIff_inclusion F.essImage Q
      (fun P ↦ (h P).trans (filteredRepresentablesOf_iff_isIndObject P))) ≪≫
    F.toEssImageCompι

end GenericIndAdapter

/-! ### Core Ind essential image on `FinAct G` -/

section CoreInd

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The full subcategory of finite continuous discrete `G`-sets. -/
abbrev FinAct (G : Type u) [Group G] [TopologicalSpace G] := (isFiniteAction G).FullSubcategory

/-- Presheaves on finite continuous discrete `G`-sets. -/
abbrev PSh (G : Type u) [Group G] [TopologicalSpace G] := (FinAct G)ᵒᵖ ⥤ Type u

/-- On `FinAct G`, the Yoneda embedding agrees naturally with restricted Yoneda `probes G`. -/
def finiteYonedaComparison : (yoneda : FinAct G ⥤ PSh G) ≅ (isFiniteAction G).ι ⋙ probes G :=
  NatIso.ofComponents (fun Z =>
    NatIso.ofComponents (fun W => Equiv.toIso
      (show (W.unop ⟶ Z) ≃ (W.unop.obj ⟶ Z.obj) from
        { toFun := fun f => f.hom
          invFun := ObjectProperty.homMk
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })) (by intros; rfl))
    (by intro A B f; ext W h; rfl)

/-- The predicate of presheaves on `FinAct G` admitting a small filtered colimit presentation by
Yoneda representables. -/
def filteredRepresentables (G : Type u) [Group G] [TopologicalSpace G] : ObjectProperty (PSh G) :=
  filteredRepresentablesOf (FinAct G)

theorem filteredRepresentables_iff_isIndObject (P : PSh G) :
    filteredRepresentables G P ↔ IsIndObject P :=
  filteredRepresentablesOf_iff_isIndObject P

section CompactGroup

variable [CompactSpace G] {J : Type u} [SmallCategory J] [IsFiltered J]

/-- For compact `G`, `probes G` preserves every small filtered colimit cocone in `CAct G`. -/
noncomputable def probeMapIsColimit {D : J ⥤ CAct G} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((probes G).mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro Z
  let : Finite (Carrier Z.unop.obj.obj) := Z.unop.property
  let := finite_preserves Z.unop.obj D
  exact isColimitOfPreserves (coyoneda.obj (Opposite.op Z.unop.obj)) hc

/-- Comparison isomorphism between `F ⋙ yoneda` and `(F ⋙ ι) ⋙ probes G`. -/
def representableDiagramIso (F : J ⥤ FinAct G) :
    F ⋙ yoneda ≅ (F ⋙ (isFiniteAction G).ι) ⋙ probes G :=
  Functor.isoWhiskerLeft F finiteYonedaComparison ≪≫ (Functor.associator _ _ _).symm

/-- View the `probes G`-image of a cocone of finite actions as a cocone on `F ⋙ yoneda`. -/
def asRepresentables {F : J ⥤ FinAct G} (c : Cocone (F ⋙ (isFiniteAction G).ι)) :
    Cocone (F ⋙ yoneda) :=
  (Cocone.precompose (representableDiagramIso F).hom).obj ((probes G).mapCocone c)

/-- Colimit cocones of finite actions map to colimit cocones of representable presheaves. -/
noncomputable def isColimitAsRepresentables {F : J ⥤ FinAct G}
    {c : Cocone (F ⋙ (isFiniteAction G).ι)} (hc : IsColimit c) :
    IsColimit (asRepresentables c) :=
  (IsColimit.precomposeHomEquiv (representableDiagramIso F) _).symm (probeMapIsColimit hc)

/-- The canonical diagram of finite invariant subactions of a continuous discrete `G`-set. -/
def stageDiagram (X : CAct G) : Stage X.obj ⥤ FinAct G :=
  (isFiniteAction G).lift (continuousStages X) (fun s => s.2.1.to_subtype)

/-- The canonical filtered cocone of representables presenting `(probes G).obj X`. -/
noncomputable def canonicalPresentation (X : CAct G) : Cocone (stageDiagram X ⋙ yoneda) :=
  asRepresentables (F := stageDiagram X) (continuousCocone X)

/-- `canonicalPresentation X` is a colimit cocone. -/
noncomputable def canonicalPresentationIsColimit (X : CAct G) :
    IsColimit (canonicalPresentation X) :=
  isColimitAsRepresentables (F := stageDiagram X) (isColimit_continuous X)

/-- Realization of an arbitrary small filtered colimit `c` of Yoneda representables by the
colimit continuous discrete `G`-set of the underlying finite-action diagram. -/
noncomputable def realizationIso (F : J ⥤ FinAct G) {c : Cocone (F ⋙ yoneda)} (hc : IsColimit c) :
    (probes G).obj (internalCocone (F ⋙ (isFiniteAction G).ι)).pt ≅ c.pt :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitAsRepresentables (F := F) (internalIsColimit (F ⋙ (isFiniteAction G).ι))) hc

/-- `realizationIso` carries every generator leg to the prescribed cocone leg. -/
theorem realization_on_generator (F : J ⥤ FinAct G) {c : Cocone (F ⋙ yoneda)} (hc : IsColimit c)
    (j : J) :
    (asRepresentables (F := F) (internalCocone (F ⋙ (isFiniteAction G).ι))).ι.app j ≫
      (realizationIso F hc).hom = c.ι.app j :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitAsRepresentables (F := F) (internalIsColimit (F ⋙ (isFiniteAction G).ι))) hc j

/-- Pointwise evaluation of `realization_on_generator` on any probe `g : Z ⟶ F.obj j`. -/
theorem realization_on_element (F : J ⥤ FinAct G) {c : Cocone (F ⋙ yoneda)} (hc : IsColimit c)
    (j : J) (Z : FinAct G) (g : Z ⟶ F.obj j) :
    (realizationIso F hc).hom.app (Opposite.op Z)
      (g.hom ≫ (internalCocone (F ⋙ (isFiniteAction G).ι)).ι.app j) =
      (c.ι.app j).app (Opposite.op Z) g :=
  congrArg (fun f : yoneda.obj (F.obj j) ⟶ c.pt => f.app (Opposite.op Z) g)
    (realization_on_generator F hc j)

/-- Essential image characterization: a presheaf on `FinAct G` is realized by an arbitrary
continuous discrete `G`-set if and only if it is a small filtered colimit of representables. -/
theorem essImage_iff (P : PSh G) : (probes G).essImage P ↔ filteredRepresentables G P := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨Stage X.obj, inferInstance, inferInstance, stageDiagram X, canonicalPresentation X,
      ⟨canonicalPresentationIsColimit X⟩, ⟨e⟩⟩
  · rintro ⟨I, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩
    exact ⟨(internalCocone (F ⋙ (isFiniteAction G).ι)).pt, ⟨realizationIso F hc ≪≫ e⟩⟩

/-- Essential image characterization in terms of Mathlib's `IsIndObject`. -/
theorem essImage_iff_isIndObject (P : PSh G) : (probes G).essImage P ↔ IsIndObject P :=
  (essImage_iff P).trans (filteredRepresentables_iff_isIndObject P)

/-- Equivalence between `CAct G` and the full subcategory of `filteredRepresentables G`. -/
noncomputable def equivalence : CAct G ≌ (filteredRepresentables G).FullSubcategory := by
  have he : (probes G).essImage = filteredRepresentables G := by
    funext P; exact propext (essImage_iff P)
  rw [← he]
  let := (fullyFaithful_probes (G := G)).full
  let := (fullyFaithful_probes (G := G)).faithful
  exact (probes G).toEssImage.asEquivalence

/-- Equivalence between `CAct G` and Mathlib's hom-shrunken `Ind (FinAct G)`. -/
noncomputable def stockIndEquivalence : CAct G ≌ Ind (FinAct G) := by
  letI := (fullyFaithful_probes (G := G)).full
  letI := (fullyFaithful_probes (G := G)).faithful
  exact realizationEquivalenceToInd (probes G) (fun P ↦ essImage_iff P)

/-- `stockIndEquivalence` commutes with `Ind.inclusion (FinAct G)` up to natural isomorphism with
the original restricted Yoneda functor `probes G`. -/
noncomputable def stockIndEquivalence_compInclusion :
    (stockIndEquivalence (G := G)).functor ⋙ Ind.inclusion (FinAct G) ≅ probes G := by
  letI := (fullyFaithful_probes (G := G)).full
  letI := (fullyFaithful_probes (G := G)).faithful
  exact realizationEquivalenceToInd_compInclusion (probes G) (fun P ↦ essImage_iff P)

end CompactGroup

end CoreInd

/-! ### Small finitely cocomplete model `SmallFinAct G` and `LeftExactFunctor` equivalence -/

section SmallModel

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Small codes for finite continuous discrete `G`-sets on `ULift.{u} (Fin card)`.
Lives in `Type u` (no compactness assumption on `G`). -/
structure FinActCode (G : Type u) [Group G] [TopologicalSpace G] : Type u where
  /-- Cardinality of the underlying finite set. -/
  card : ℕ
  /-- Left action of `G` on `ULift.{u} (Fin card)`. -/
  act : G → ULift.{u} (Fin card) → ULift.{u} (Fin card)
  /-- Unit law for the action. -/
  act_one : ∀ x, act 1 x = x
  /-- Associativity law for the left action. -/
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  /-- Continuity of each orbit map into the discrete topology. -/
  continuous_act : ∀ x, @Continuous G (ULift.{u} (Fin card)) _ ⊥ (fun g => act g x)

/-- The `SingleObj G ⥤ Type u` action functor encoded by a `FinActCode G`. -/
def FinActCode.toAction (c : FinActCode G) : SingleObj G ⥤ Type u where
  obj _ := ULift.{u} (Fin c.card)
  map g := ↾c.act g
  map_id _ := ConcreteCategory.hom_ext _ _ (fun x => c.act_one x)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun x => c.act_mul g f x)

/-- The finite continuous discrete `G`-set associated to a `FinActCode G`. -/
def FinActCode.toFinAct (c : FinActCode G) : FinAct G :=
  ⟨⟨c.toAction, fun x => c.continuous_act x⟩, (inferInstance : Finite (ULift.{u} (Fin c.card)))⟩

/-- A genuinely `u`-small model of finite continuous discrete `G`-sets, with all genuine
`G`-equivariant morphisms. -/
abbrev SmallFinAct (G : Type u) [Group G] [TopologicalSpace G] :=
  InducedCategory (FinAct G) (FinActCode.toFinAct (G := G))

/-- The canonical fully faithful inclusion `SmallFinAct G ⥤ FinAct G`. -/
def smallFinActInclusion : SmallFinAct G ⥤ FinAct G :=
  inducedFunctor (FinActCode.toFinAct (G := G))

instance : (smallFinActInclusion (G := G)).Full :=
  inferInstanceAs (inducedFunctor _).Full

instance : (smallFinActInclusion (G := G)).Faithful :=
  inferInstanceAs (inducedFunctor _).Faithful

/-- Conjugate a finite continuous `G`-set along an equivalence `Carrier X ≃ ULift (Fin n)` to
obtain an isomorphic `FinActCode G`. -/
def finActCodeOfEquiv (X : FinAct G) (n : ℕ) (e : Carrier X.obj.obj ≃ ULift.{u} (Fin n)) :
    FinActCode G where
  card := n
  act g y := e (FiniteInvariantStages.act X.obj.obj g (e.symm y))
  act_one y := by
    have h1 : FiniteInvariantStages.act X.obj.obj 1 (e.symm y) = e.symm y :=
      ConcreteCategory.congr_hom (X.obj.obj.map_id (SingleObj.star G)) (e.symm y)
    rw [h1, e.apply_symm_apply]
  act_mul g h y := by
    rw [e.symm_apply_apply]
    have hm : FiniteInvariantStages.act X.obj.obj (g * h) (e.symm y) =
        FiniteInvariantStages.act X.obj.obj g
          (FiniteInvariantStages.act X.obj.obj h (e.symm y)) :=
      ConcreteCategory.congr_hom (X.obj.obj.map_comp (X := SingleObj.star G)
        (Y := SingleObj.star G) (Z := SingleObj.star G) h g) (e.symm y)
    rw [hm]
  continuous_act y := by
    let : TopologicalSpace (Carrier X.obj.obj) := ⊥
    let : DiscreteTopology (Carrier X.obj.obj) := ⟨rfl⟩
    let : TopologicalSpace (ULift.{u} (Fin n)) := ⊥
    exact (continuous_of_discreteTopology (f := e)).comp (X.obj.property (e.symm y))

/-- The canonical isomorphism `(finActCodeOfEquiv X n e).toFinAct ≅ X` in `FinAct G`. -/
def finActCodeOfEquivIso (X : FinAct G) (n : ℕ) (e : Carrier X.obj.obj ≃ ULift.{u} (Fin n)) :
    (finActCodeOfEquiv X n e).toFinAct ≅ X := by
  let hom₀ : (finActCodeOfEquiv X n e).toAction ⟶ X.obj.obj :=
    SingleObj.natTrans (↾e.symm) (fun g =>
      ConcreteCategory.hom_ext _ _ (fun y => by
        change e.symm (e (FiniteInvariantStages.act X.obj.obj g (e.symm y))) =
          FiniteInvariantStages.act X.obj.obj g (e.symm y)
        exact e.symm_apply_apply _))
  let inv₀ : X.obj.obj ⟶ (finActCodeOfEquiv X n e).toAction :=
    SingleObj.natTrans (↾e) (fun g =>
      ConcreteCategory.hom_ext _ _ (fun x => by
        change e (FiniteInvariantStages.act X.obj.obj g x) =
          e (FiniteInvariantStages.act X.obj.obj g (e.symm (e x)))
        rw [e.symm_apply_apply]))
  have iso₀ : (finActCodeOfEquiv X n e).toAction ≅ X.obj.obj :=
    { hom := hom₀
      inv := inv₀
      hom_inv_id := by
        apply NatTrans.ext
        funext _
        exact ConcreteCategory.hom_ext _ _ (fun y => e.apply_symm_apply y)
      inv_hom_id := by
        apply NatTrans.ext
        funext _
        exact ConcreteCategory.hom_ext _ _ (fun x => e.symm_apply_apply x) }
  exact ObjectProperty.isoMk _ (ObjectProperty.isoMk _ iso₀)

instance : (smallFinActInclusion (G := G)).EssSurj where
  mem_essImage X := by
    let : Finite (Carrier X.obj.obj) := X.property
    obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin (Carrier X.obj.obj)
    let e : Carrier X.obj.obj ≃ ULift.{u} (Fin n) := e₀.trans Equiv.ulift.symm
    exact ⟨finActCodeOfEquiv X n e, ⟨finActCodeOfEquivIso X n e⟩⟩

instance : (smallFinActInclusion (G := G)).IsEquivalence := {}

/-- `SmallFinAct G` is equivalent to `FinAct G` (without assuming compactness of `G`). -/
noncomputable def smallFinActEquivalence : SmallFinAct G ≌ FinAct G :=
  (smallFinActInclusion (G := G)).asEquivalence

/-- Finite colimits exist in `FinAct G` and are computed pointwise in `SingleObj G ⥤ Type u`
(without assuming compactness of `G`). -/
instance hasFiniteColimits_finAct : HasFiniteColimits (FinAct G) where
  out J _ _ := by
    refine ⟨fun D => ?_⟩
    let D₀ : J ⥤ SingleObj G ⥤ Type u := D ⋙ (isFiniteAction G).ι ⋙ (discreteContinuous G).ι
    let c₀ : Cocone D₀ := colimit.cocone D₀
    let hc₀ : IsColimit c₀ := colimit.isColimit D₀
    let ev : (SingleObj G ⥤ Type u) ⥤ Type u := (evaluation (SingleObj G) (Type u)).obj (SingleObj.star G)
    let hcStar : IsColimit (ev.mapCocone c₀) := isColimitOfPreserves ev hc₀
    have hCont : discreteContinuous G c₀.pt := by
      intro x
      obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hcStar x
      let f : Carrier (D.obj j).obj.obj → Carrier c₀.pt :=
        fun z => (c₀.ι.app j).app (SingleObj.star G) z
      let : TopologicalSpace (Carrier (D.obj j).obj.obj) := ⊥
      let : DiscreteTopology (Carrier (D.obj j).obj.obj) := ⟨rfl⟩
      let : TopologicalSpace (Carrier c₀.pt) := ⊥
      have heq : (fun g : G => FiniteInvariantStages.act c₀.pt g x) =
          f ∘ (fun g : G => FiniteInvariantStages.act (D.obj j).obj.obj g y) := by
        funext g
        change FiniteInvariantStages.act c₀.pt g x =
          (c₀.ι.app j).app (SingleObj.star G) (FiniteInvariantStages.act (D.obj j).obj.obj g y)
        rw [← hy]
        exact ((c₀.ι.app j).naturality_apply
          (X := SingleObj.star G) (Y := SingleObj.star G) g y).symm
      rw [heq]
      exact (continuous_of_discreteTopology (f := f)).comp ((D.obj j).obj.property y)
    have hFin : Finite (Carrier c₀.pt) := by
      let : ∀ j : J, Finite (Carrier (D.obj j).obj.obj) := fun j => (D.obj j).property
      refine Finite.of_surjective
        (fun p : Σ j : J, Carrier (D.obj j).obj.obj =>
          (c₀.ι.app p.1).app (SingleObj.star G) p.2) ?_
      intro x
      obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hcStar x
      exact ⟨⟨j, y⟩, hy⟩
    let ptFin : FinAct G := ⟨⟨c₀.pt, hCont⟩, hFin⟩
    let cFin : Cocone D :=
      { pt := ptFin
        ι :=
          { app := fun j => ObjectProperty.homMk (ObjectProperty.homMk (c₀.ι.app j))
            naturality := fun i j f => by
              apply ObjectProperty.hom_ext
              apply ObjectProperty.hom_ext
              exact c₀.w f } }
    have hcFin : IsColimit cFin :=
      isColimitOfReflects (isFiniteAction G).ι
        (isColimitOfReflects (discreteContinuous G).ι hc₀)
    exact ⟨⟨cFin, hcFin⟩⟩

/-- `SmallFinAct G` has all finite colimits (without assuming compactness of `G`). -/
instance hasFiniteColimits_smallFinAct : HasFiniteColimits (SmallFinAct G) where
  out _ _ _ :=
    Adjunction.hasColimitsOfShape_of_equivalence (smallFinActEquivalence (G := G)).functor

/-- Restricted Yoneda on the genuinely small model `SmallFinAct G`. -/
abbrev smallProbes (G : Type u) [Group G] [TopologicalSpace G] :
    CAct G ⥤ (SmallFinAct G)ᵒᵖ ⥤ Type u :=
  Presheaf.restrictedYoneda (smallFinActInclusion (G := G) ⋙ (isFiniteAction G).ι)

/-- Natural isomorphism identifying `smallProbes G` with `probes G` followed by precomposition
along `smallFinActInclusion.op`. -/
def smallProbesIsoWhisker :
    smallProbes G ≅ probes G ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj
      (smallFinActInclusion (G := G)).op :=
  NatIso.ofComponents (fun X =>
    NatIso.ofComponents (fun c => Iso.refl _) (by intros; rfl)) (by intros; rfl)

/-- The presheaf-category equivalence induced by `smallFinActEquivalence`, whose forward functor
is precomposition along `smallFinActInclusion.op`. -/
noncomputable def presheafSmallEquiv :
    PSh G ≌ (SmallFinAct G)ᵒᵖ ⥤ Type u :=
  (smallFinActEquivalence (G := G)).op.symm.congrLeft

/-- Restricting a representable presheaf on `FinAct G` along `smallFinActInclusion.op` yields
the corresponding representable on `SmallFinAct G`. -/
noncomputable def yonedaWhiskerSmallIso :
    yoneda ≅ (smallFinActInclusion (G := G)) ⋙ yoneda ⋙
      (Functor.whiskeringLeft _ _ (Type u)).obj (smallFinActInclusion (G := G)).op :=
  NatIso.ofComponents (fun c =>
    NatIso.ofComponents (fun d =>
      Equiv.toIso
        { toFun := fun f => (smallFinActInclusion (G := G)).map f
          invFun := fun f => (smallFinActInclusion (G := G)).preimage f
          left_inv := fun f => (smallFinActInclusion (G := G)).preimage_map f
          right_inv := fun f => (smallFinActInclusion (G := G)).map_preimage f })
      (by
        intro d₁ d₂ u
        ext f
        exact (smallFinActInclusion (G := G)).map_comp u.unop f))
    (by
      intro c₁ c₂ f
      ext d g
      exact (smallFinActInclusion (G := G)).map_comp g f)

section CompactSmall

variable [CompactSpace G]

/-- `smallProbes G` is fully faithful for compact `G`. -/
noncomputable def fullyFaithful_smallProbes : (smallProbes G).FullyFaithful := by
  letI : ((Functor.whiskeringLeft (SmallFinAct G)ᵒᵖ (FinAct G)ᵒᵖ (Type u)).obj
      (smallFinActInclusion (G := G)).op).IsEquivalence :=
    (presheafSmallEquiv (G := G)).isEquivalence_functor
  exact ((fullyFaithful_probes (G := G)).comp
    (Functor.FullyFaithful.ofFullyFaithful _)).ofIso (smallProbesIsoWhisker (G := G)).symm

/-- For compact `G`, the essential image of `smallProbes G` is precisely
`filteredRepresentablesOf (SmallFinAct G)`. -/
theorem smallProbes_essImage_iff (P : (SmallFinAct G)ᵒᵖ ⥤ Type u) :
    (smallProbes G).essImage P ↔ filteredRepresentablesOf (SmallFinAct G) P := by
  let E := presheafSmallEquiv (G := G)
  have hcomp : smallProbes G ≅ probes G ⋙ E.functor := smallProbesIsoWhisker (G := G)
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    obtain ⟨I, _, _, F, c, ⟨hc⟩, ⟨e₀⟩⟩ :=
      (essImage_iff ((probes G).obj X)).mp ⟨X, ⟨Iso.refl _⟩⟩
    let F' : I ⥤ SmallFinAct G := F ⋙ (smallFinActEquivalence (G := G)).inverse
    let diagIso : F' ⋙ yoneda ≅ (F ⋙ yoneda) ⋙ E.functor :=
      Functor.isoWhiskerLeft F' (yonedaWhiskerSmallIso (G := G)) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.associator F (smallFinActEquivalence (G := G)).inverse
            (smallFinActInclusion (G := G)) ≪≫
            Functor.isoWhiskerLeft F (smallFinActEquivalence (G := G)).counitIso ≪≫
            Functor.rightUnitor F)
          (yoneda ⋙ E.functor) ≪≫
        (Functor.associator _ _ _).symm
    let c' : Cocone (F' ⋙ yoneda) := (Cocone.precompose diagIso.hom).obj (E.functor.mapCocone c)
    have hc' : IsColimit c' :=
      (IsColimit.precomposeHomEquiv diagIso _).symm (isColimitOfPreserves E.functor hc)
    exact ⟨I, inferInstance, inferInstance, F', c', ⟨hc'⟩,
      ⟨E.functor.mapIso e₀ ≪≫ (hcomp.app X).symm ≪≫ e⟩⟩
  · rintro ⟨I, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩
    let F₀ : I ⥤ FinAct G := F ⋙ smallFinActInclusion (G := G)
    let diagIso : F₀ ⋙ yoneda ≅ (F ⋙ yoneda) ⋙ E.inverse := by
      refine (Functor.rightUnitor (F₀ ⋙ yoneda)).symm ≪≫
        Functor.isoWhiskerLeft (F₀ ⋙ yoneda) E.unitIso ≪≫
        (Functor.associator (F₀ ⋙ yoneda) E.functor E.inverse).symm ≪≫
        Functor.isoWhiskerRight ?_ E.inverse
      exact Functor.associator F (smallFinActInclusion (G := G)) (yoneda ⋙ E.functor) ≪≫
        Functor.isoWhiskerLeft F (yonedaWhiskerSmallIso (G := G)).symm
    let c₀ : Cocone (F₀ ⋙ yoneda) := (Cocone.precompose diagIso.hom).obj (E.inverse.mapCocone c)
    have hc₀ : IsColimit c₀ :=
      (IsColimit.precomposeHomEquiv diagIso _).symm (isColimitOfPreserves E.inverse hc)
    obtain ⟨X, ⟨eX⟩⟩ := (essImage_iff (E.inverse.obj P)).mpr
      ⟨I, inferInstance, inferInstance, F₀, c₀, ⟨hc₀⟩, ⟨E.inverse.mapIso e⟩⟩
    exact ⟨X, ⟨hcomp.app X ≪≫ E.functor.mapIso eX ≪≫ E.counitIso.app P⟩⟩

/-- For compact `G`, the essential image of `smallProbes G` is precisely `IsIndObject`. -/
theorem smallProbes_essImage_iff_isIndObject (P : (SmallFinAct G)ᵒᵖ ⥤ Type u) :
    (smallProbes G).essImage P ↔ IsIndObject P :=
  (smallProbes_essImage_iff P).trans (filteredRepresentablesOf_iff_isIndObject P)

/-- For compact `G`, a presheaf on the small finitely cocomplete category `SmallFinAct G` is
realized by a continuous discrete `G`-set if and only if it preserves finite limits. -/
theorem smallProbes_essImage_iff_preservesFiniteLimits (P : (SmallFinAct G)ᵒᵖ ⥤ Type u) :
    (smallProbes G).essImage P ↔ PreservesFiniteLimits P :=
  (smallProbes_essImage_iff_isIndObject P).trans (isIndObject_iff_preservesFiniteLimits P)

/-- Equivalence `CAct G ≌ Ind (SmallFinAct G)` for compact `G`. -/
noncomputable def smallIndEquivalence : CAct G ≌ Ind (SmallFinAct G) := by
  letI := (fullyFaithful_smallProbes (G := G)).full
  letI := (fullyFaithful_smallProbes (G := G)).faithful
  exact realizationEquivalenceToInd (smallProbes G) (fun P ↦ smallProbes_essImage_iff P)

/-- `smallIndEquivalence` commutes with `Ind.inclusion (SmallFinAct G)` up to natural isomorphism
with `smallProbes G`. -/
noncomputable def smallIndEquivalence_compInclusion :
    (smallIndEquivalence (G := G)).functor ⋙ Ind.inclusion (SmallFinAct G) ≅ smallProbes G := by
  letI := (fullyFaithful_smallProbes (G := G)).full
  letI := (fullyFaithful_smallProbes (G := G)).faithful
  exact realizationEquivalenceToInd_compInclusion (smallProbes G)
    (fun P ↦ smallProbes_essImage_iff P)

/-- For compact `G`, the category of continuous discrete `G`-sets is equivalent to the category
of left-exact presheaves on the small finitely cocomplete model `SmallFinAct G`. -/
noncomputable def leftExactEquivalence :
    CAct G ≌ LeftExactFunctor (SmallFinAct G)ᵒᵖ (Type u) :=
  (smallIndEquivalence (G := G)).trans (Ind.leftExactFunctorEquivalence (SmallFinAct G))

end CompactSmall

end SmallModel

end HigherToposTheory.IndContinuousActions
