module

public import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation

/-!
# Colimit preservation for functors out of the ∞-category of spaces

We show that the ∞-category of spaces is `κ`-accessible for every regular cardinal `κ`, and apply
the criterion of HTT Proposition 5.5.1.9 to constant functors out of it.

* A constant functor preserves all small `κ`-filtered colimits, since filtered ∞-categories are
  weakly contractible.
* It preserves all small colimits if and only if its value is an initial object. By the criterion
  for `κ = ω` one only has to look at finite colimits of finite spaces, that is, at the initial
  object and at pushouts.

So the constant functor with value the terminal vertex of `Δ[1]` satisfies the first condition of
the criterion, but not the second.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits IsKappaSmall)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace ColimitPreservationOnCompactsExamples

noncomputable section

/-! ### Accessibility from compact generators -/

private theorem isFullyFaithful_comp {X Y Z : SSet.{v}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) :=
  (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).2 fun x y ↦
    (isIso_homotopyHomMap_comp_iff f g hf x y).2
      ((SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).1 hg _ _)

/-- A simplicial set over `A` whose sets of simplices are subsets of `T`. -/
private structure BoundedShape (T : Type u) (A : SSet.{u}) : Type u where
  carrier : SimplexCategoryᵒᵖ → Set T
  map : ∀ {d e : SimplexCategoryᵒᵖ}, (d ⟶ e) → carrier d → carrier e
  map_id : ∀ (d : SimplexCategoryᵒᵖ) (x : carrier d), map (𝟙 d) x = x
  map_comp : ∀ {d e f : SimplexCategoryᵒᵖ} (a : d ⟶ e) (b : e ⟶ f) (x : carrier d),
    map (a ≫ b) x = map b (map a x)
  label : ∀ d : SimplexCategoryᵒᵖ, carrier d → A.obj d
  label_map : ∀ {d e : SimplexCategoryᵒᵖ} (a : d ⟶ e) (x : carrier d),
    label e (map a x) = A.map a (label d x)

private def BoundedShape.toSSet {T : Type u} {A : SSet.{u}} (s : BoundedShape T A) : SSet.{u} where
  obj d := s.carrier d
  map a := TypeCat.ofHom (s.map a)
  map_id d := ConcreteCategory.hom_ext _ _ (s.map_id d)
  map_comp a b := ConcreteCategory.hom_ext _ _ (s.map_comp a b)

private def BoundedShape.diagram {T : Type u} {A : SSet.{u}} (s : BoundedShape T A) :
    s.toSSet ⟶ A where
  app d := TypeCat.ofHom (s.label d)
  naturality _ _ a := ConcreteCategory.hom_ext _ _ (s.label_map a)

private abbrev lift : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

/-- A type containing the simplices of every `κ`-small simplicial set. -/
private abbrev Bound (κ : Cardinal.{u}) : Type u :=
  κ.out × Σ (d : SimplexCategoryᵒᵖ) (e : SimplexCategory), d.unop ⟶ e

/-- Every `κ`-small diagram in the lift of `A` is isomorphic to one of a small family. -/
private theorem exists_boundedShape {A : SSet.{u}} {κ : Cardinal.{u}} {V : SSet.{u + 1}}
    (hV : IsKappaSmall V κ) (p : V ⟶ lift.obj A) :
    ∃ (s : BoundedShape (Bound κ) A) (e : V ≅ lift.obj s.toSSet),
      e.hom ≫ lift.map s.diagram = p := by
  obtain ⟨j⟩ : Nonempty (V.N ↪ κ.out) := by
    apply Cardinal.lift_mk_le'.1
    rw [Cardinal.mk_out]
    exact (show Cardinal.lift.{u} (Cardinal.mk V.N) < Cardinal.lift.{u + 1} κ from hV).le
  have hex (d : SimplexCategoryᵒᵖ) (x : V.obj d) :
      ∃ (y : V.N) (a : d.unop ⟶ ⦋y.dim⦌), V.map a.op y.simplex = x := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨m, a, _, y, hy⟩ := V.exists_nonDegenerate x
    exact ⟨SSet.N.mk y.val y.property, a, hy.symm⟩
  choose y a hya using hex
  let i (d : SimplexCategoryᵒᵖ) (x : V.obj d) : Bound κ := (j (y d x), ⟨d, _, a d x⟩)
  have hi (d) : Function.Injective (i d) := by
    intro x x' h
    have h₁ : y d x = y d x' := j.injective (congrArg Prod.fst h)
    have h₂ : (⟨⦋(y d x).dim⦌, a d x⟩ : Σ e : SimplexCategory, d.unop ⟶ e) =
        ⟨⦋(y d x').dim⦌, a d x'⟩ := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2
    rw [← hya d x, ← hya d x']
    generalize a d x = b at h₂ ⊢
    generalize a d x' = b' at h₂ ⊢
    revert b b'
    rw [h₁]
    intro b b' h₂
    have h₃ : b = b' := eq_of_heq (Sigma.mk.inj h₂).2
    rw [h₃]
  let e (d) : V.obj d ≃ Set.range (i d) := Equiv.ofInjective (i d) (hi d)
  let s : BoundedShape (Bound κ) A :=
    { carrier := fun d ↦ Set.range (i d)
      map := fun f x ↦ e _ (V.map f ((e _).symm x))
      map_id := fun d x ↦ by simp
      map_comp := fun f g x ↦ by simp
      label := fun d x ↦ (p.app d ((e d).symm x)).down
      label_map := fun f x ↦ by
        rw [Equiv.symm_apply_apply, NatTrans.naturality_apply]
        rfl }
  refine ⟨s, NatIso.ofComponents (fun d ↦ Equiv.toIso ((e d).trans Equiv.ulift.symm)) ?_, ?_⟩
  · intro d d' f
    apply ConcreteCategory.hom_ext
    intro x
    change ULift.up (e d' (V.map f x)) = ULift.up (e d' (V.map f ((e d).symm (e d x))))
    rw [Equiv.symm_apply_apply]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    change ULift.up (p.app d ((e d).symm (e d x))).down = p.app d x
    rw [Equiv.symm_apply_apply]
    rfl

open DiagramDecomposition in
set_option backward.isDefEq.respectTransparency false in
/-- Let `C` be a locally small ∞-category with small colimits, and let `g` be a small family of
`κ`-compact objects such that every object of `C` is the colimit of a small diagram of objects in
this family. Then `C` is `κ`-accessible. -/
theorem isKappaAccessibleQuasicategory_of_compactGenerators {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hloc : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (hC : AdmitsSmallColimits.{u} C) {A : SSet.{u}} (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ C)
    (hg : ∀ a, IsKappaCompactObject.{u + 1, u, u} κ (g.app (op ⦋0⦌) a))
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (p : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A) (c : simplicialRightCone K ⟶ C),
      simplicialRightConeDiagram.app K ≫ c = p ≫ g ∧ IsColimitDiagram c ∧ colimitConeApex c = x) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ := by
  have hfil : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
    ⟨inferInstance, hκ, fun {_} _ _ d ↦ hC d⟩
  -- Choose a colimit for each `κ`-small diagram in `A`, up to isomorphism.
  have hs (s : BoundedShape (Bound κ) A) : FunctorToTypes.Small.{u} (lift.obj s.toSSet) :=
    fun _ ↦ Small.mk' Equiv.ulift
  choose q hq hqc using fun s : BoundedShape (Bound κ) A ↦ @hC _ (hs s) (lift.map s.diagram ≫ g)
  let S : Set (C _⦋0⦌) := {x | IsKappaCompactObject.{u + 1, u, u} κ x} ∩
    Set.range fun s ↦ colimitConeApex (q s)
  have hS : Small.{u} S := small_subset Set.inter_subset_right
  let P : ObjectProperty C.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ S
  obtain ⟨B, hB, _, f, hf⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hloc S hS
  have : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let i := (fullSubcategory C P).ι
  refine ⟨hfil, B, inferInstance, hB, f ≫ i, ?_, fun b ↦ ?_, fun x ↦ ?_⟩
  · have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι P
    exact isFullyFaithful_comp ((SimplicialMap.isGeometricEquivalence_iff f).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).1 hi
  · exact ((mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) b).2).1
  · obtain ⟨K, _, p, c, hbase, hc, rfl⟩ := hgen x
    let T := subcomplexDiagram (smallSubcomplexFamily K κ)
    choose s e he using fun V : SmallSubcomplex K κ ↦ exists_boundedShape V.property (V.val.ι ≫ p)
    let t (V : SmallSubcomplex K κ) : simplicialRightCone V.val.toSSet ⟶ C :=
      simplicialRightConeFunctor.map (e V).hom ≫ q (s V)
    have ht (V : SmallSubcomplex K κ) :
        simplicialRightConeDiagram.app V.val.toSSet ≫ t V = V.val.ι ≫ p ≫ g := by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hq,
        Functor.id_map, ← Category.assoc, he, Category.assoc]
    have htc (V : SmallSubcomplex K κ) : IsColimitDiagram (t V) :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso (e V).hom) (q (s V))).1 (hqc (s V))
    have htb (V : SmallSubcomplex K κ) (k : V.val.toSSet _⦋0⦌) :
        IsKappaCompactObject.{u + 1, u, u} κ
          ((simplicialRightConeDiagram.app V.val.toSSet ≫ t V).app (op ⦋0⦌) k) := by
      rw [ht V]
      exact hg ((V.val.ι ≫ p).app (op ⦋0⦌) k)
    have htk (V : SmallSubcomplex K κ) :
        IsKappaCompactObject.{u + 1, u, u} κ (colimitConeApex (t V)) :=
      IsKappaCompactObject.of_isColimitDiagram_isKappaSmall.{u, u + 1, u} hfil V.property (t V)
        (htc V) (htb V)
    have htq (V : SmallSubcomplex K κ) : colimitConeApex (t V) = colimitConeApex (q (s V)) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ _ ≫ q (s V)) = _
      rw [← Category.assoc, ← simplicialRightConePoint.naturality]
      rfl
    -- The colimits of the `κ`-small subdiagrams form a `κ`-filtered diagram with colimit `x`.
    obtain ⟨r, hr, hcones⟩ := exists_decomposition_extension T (p ≫ g) t ht htc
    have hrc (V : SmallSubcomplex K κ) : IsColimitDiagram (coneMap T V ≫ r) :=
      (hcones V).symm ▸ htc V
    obtain ⟨b, hb, hbc⟩ := exists_cone_over_prefix T r hrc c (hr.trans hbase.symm)
    obtain ⟨h₀, h₁⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
    have hbn := (isColimitDiagram_prefix_iff_nerve T r hrc
      (isRightAnodyne_nerveInclusion T h₀ h₁) b hb).1 (hbc.symm ▸ hc)
    let N := nerve (SmallSubcomplex K κ)
    let c' : simplicialRightCone N ⟶ C := simplicialRightConeFunctor.map (nerveInclusion T) ≫ b
    have hc' : simplicialRightConeDiagram.app N ≫ c' = nerveInclusion T ≫ r := by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hb]
      rfl
    have hrange (V : N _⦋0⦌) : P (HomotopyCategory.mk ((nerveInclusion T ≫ r).app (op ⦋0⦌) V)) := by
      obtain ⟨V, rfl⟩ := nerveEquiv.symm.surjective V
      have h : (nerveInclusion T ≫ r).app (op ⦋0⦌) (nerveEquiv.symm V) =
          colimitConeApex (t V) := by
        rw [← hcones V]
        exact congrArg (r.app (op ⦋0⦌)) (coneMap_vertex T V).symm
      change (nerveInclusion T ≫ r).app (op ⦋0⦌) (nerveEquiv.symm V) ∈ S
      rw [h]
      exact ⟨htk V, s V, (htq V).symm⟩
    let d : N ⟶ (fullSubcategory C P : SSet.{u + 1}) :=
      Subcomplex.lift (nerveInclusion T ≫ r) (range_le_fullSubcategory_of_vertices _ _ hrange)
    have hd : d ≫ i = nerveInclusion T ≫ r := Subcomplex.lift_ι _ _
    obtain ⟨f', -, hf'⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
    have h : AreHomotopic (simplicialRightConeDiagram.app N ≫ c') ((d ≫ f') ≫ f ≫ i) := by
      have h := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hf').comp_left d).comp_right i
      rw [Category.comp_id] at h
      rw [hc', ← hd]
      simpa only [Category.assoc] using h.symm
    have : Mono (simplicialRightConeDiagram.app N) :=
      LeanFormalizations.Quasicategories.mono_inl _ _
    obtain ⟨c'', hc'', hh⟩ := exists_homotopic_extension_of_base _ c' h
    obtain ⟨j⟩ := hh.nonempty_iso_app (simplicialRightConeVertex N)
    refine ⟨N, small_nerve_smallSubcomplex.{u} K κ, SmallSubcomplex.isKappaFiltered_nerve hκ,
      d ≫ f', c'', hc'', (isColimitDiagram_iff_of_areHomotopic hh).1 hbn, ⟨j.symm ≪≫ eqToIso ?_⟩⟩
    apply congrArg HomotopyCategory.mk
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ _ ≫ b) =
      SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c)
    rw [← hbc, ← Category.assoc, ← Category.assoc, ← simplicialRightConePoint.naturality,
      ← simplicialRightConePoint.naturality]
    rfl

/-! ### Presheaves and spaces -/

/-- Completely compact objects are `κ`-compact. -/
private theorem isKappaCompactObject_of_isCompletelyCompact {C : SSet.{v}} [C.Quasicategory]
    {κ : Cardinal.{w}} (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ) {x : C _⦋0⦌}
    (hx : IsCompletelyCompact.{u, v} x) : IsKappaCompactObject.{v, w, u} κ x := by
  refine (isKappaCompactObject_iff_geometric x).2 ⟨hC, fun {K} _ _ c hc ↦ ?_⟩
  have h := (zigzag_pullback c (fixedSource_zigzag_pointUnder x)).geometric_restriction_iff
    (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at h
  exact h.1 (hx c hc)

/-- The presheaves on a small simplicial set form a `κ`-accessible ∞-category, for every regular
cardinal `κ`. -/
theorem isKappaAccessibleQuasicategory_printedPresheaves (A : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) : IsKappaAccessibleQuasicategory.{u + 1, u, u} (printedPresheaves A) κ := by
  have hC : AdmitsSmallColimits.{u} (printedPresheaves A) := admitsSmallColimits_printedPresheaves A
  refine isKappaAccessibleQuasicategory_of_compactGenerators hκ (locallySmall_printedPresheaves A)
    hC (printedYonedaEmbedding A) (fun a ↦ ?_) fun X ↦ ?_
  · obtain ⟨a, rfl⟩ := ULift.up_surjective a
    exact isKappaCompactObject_of_isCompletelyCompact ⟨inferInstance, hκ, fun {_} _ _ d ↦ hC d⟩
      (isCompletelyCompact_printedYonedaVertex a)
  · exact ⟨_, printedYonedaDensityIndex_degreewiseSmall A X, _, printedYonedaDensityCone A X,
      printedYonedaDensityCone_diagram A X, isColimitDiagram_printedYonedaDensityCone A X,
      (congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex A X)).trans
        (SSet.yonedaEquiv_const X)⟩

/-- The ∞-category of spaces is `κ`-accessible, for every regular cardinal `κ`. -/
theorem isKappaAccessibleQuasicategory_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} spaces.{u} κ :=
  isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso presheaves.pointIso.{u}.hom)
    (isKappaAccessibleQuasicategory_printedPresheaves (Δ[0] : SSet.{u}) hκ)

theorem admitsSmallColimits_spaces : AdmitsSmallColimits.{u} spaces.{u} :=
  admitsSmallColimits_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso presheaves.pointIso.{u}.hom)
    (admitsSmallColimits_printedPresheaves (Δ[0] : SSet.{u}))

/-! ### Constant functors out of spaces -/

/-- The empty space. -/
abbrev emptySpace : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty)

private def isInitial_emptySpace : Limits.IsInitial emptySpace.{u}.obj :=
  Functor.isInitialConst _ Types.isInitialPEmpty

variable {D : SSet.{u + 1}} [D.Quasicategory]

/-- A constant functor out of spaces preserves small `κ`-filtered colimits. -/
theorem isSmallKappaContinuous_const {κ : Cardinal.{u}} (hκ : κ.IsRegular) (x : D _⦋0⦌) :
    IsSmallKappaContinuous.{u + 1, u, u} (SSet.const x : spaces.{u} ⟶ D) κ := by
  refine ⟨(isKappaAccessibleQuasicategory_spaces hκ).1, inferInstance, fun {K} _ hK c _ ↦ ?_⟩
  exact isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible x

/-- A constant functor out of spaces preserves finite colimits if and only if its value is
initial. -/
theorem preservesFiniteColimits_const_iff (x : D _⦋0⦌) :
    PreservesFiniteColimits (SSet.const x : spaces.{u} ⟶ D) ↔
      LeanFormalizations.Quasicategories.IsInitial D x := by
  have hfin : AdmitsFiniteColimits spaces.{u} := fun K _ d ↦ by
    have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
    exact admitsSmallColimits_spaces d
  rw [preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts hfin]
  have hv (z : spaces.{u} _⦋0⦌) : (SSet.const x : spaces.{u} ⟶ D).app (op ⦋0⦌) z = x := by
    have h := congrArg SSet.yonedaEquiv ((SSet.const_comp (X := Δ[0]) z
      (SSet.const x : spaces.{u} ⟶ D)).symm.trans (SSet.comp_const _ _))
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  constructor
  · intro h
    exact hv _ ▸ h.1 _ (spaces_initial_of_empty emptySpace.{u} isInitial_emptySpace)
  · refine fun hx ↦ ⟨fun _ _ ↦ (hv _).symm ▸ hx, fun c _ ↦ ?_⟩
    have hhorn : IsWeaklyContractible (Λ[2, 0] : SSet.{u + 1}) :=
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions
          (anodyneExtensions.horn_ι (0 : Fin 3)))).2 (isWeaklyContractible_stdSimplex _)
    exact isColimitDiagram_const_of_isWeaklyContractible hhorn x

/-- A constant functor out of spaces preserves small colimits if and only if its value is initial:
by the criterion for `κ = ω`, only finite colimits have to be checked. -/
theorem preservesSmallColimits_const_iff (x : D _⦋0⦌) :
    PreservesSmallColimits.{u} (SSet.const x : spaces.{u} ⟶ D) ↔
      LeanFormalizations.Quasicategories.IsInitial D x := by
  rw [← preservesFiniteColimits_const_iff]
  constructor
  · intro h K _ c hc
    have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
    exact h c hc
  · intro h
    exact (preservesSmallColimits_iff_filteredColimits_and_finiteColimits_compactObjects.{u, u + 1}
      (isKappaAccessibleQuasicategory_spaces Cardinal.isRegular_aleph0) admitsSmallColimits_spaces
        _).2 ⟨isSmallKappaContinuous_const Cardinal.isRegular_aleph0 x, fun K _ c hc _ ↦ h K c hc⟩

/-- The terminal vertex of `Δ[1]` is not initial. -/
private theorem not_isInitial_terminalVertex :
    ¬ LeanFormalizations.Quasicategories.IsInitial (Δ[1] : SSet.{u})
      (stdSimplex.obj₀Equiv.symm 1) := by
  intro h
  obtain ⟨e, h₁, h₀⟩ := h.exists_hom (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨e, rfl⟩ := stdSimplex.objEquiv.symm.surjective e
  have h₁' : e.toOrderHom 0 = 1 := congrArg stdSimplex.obj₀Equiv h₁
  have h₀' : e.toOrderHom 1 = 0 := congrArg stdSimplex.obj₀Equiv h₀
  have := e.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  rw [h₁', h₀'] at this
  exact absurd this (by decide)

/-- The first condition of the criterion does not imply the second: the constant functor from spaces
to `Δ[1]` with value the terminal vertex is `κ`-continuous, but it does not preserve `κ`-small
colimits of `κ`-compact spaces. In particular it does not preserve small colimits. -/
theorem terminalVertex_isSmallKappaContinuous_and_not_preservesKappaSmallColimits
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    let f : spaces.{u} ⟶ (Δ[1] : SSet.{u + 1}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    IsSmallKappaContinuous.{u + 1, u, u} f κ ∧
      ¬ PreservesKappaSmallColimits ((kappaCompactObjects.{u + 1, u, u} spaces.{u} κ).ι ≫ f) κ ∧
      ¬ PreservesSmallColimits.{u} f := by
  intro f
  have hf := isSmallKappaContinuous_const hκ (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet) _⦋0⦌)
  have hf' : ¬ PreservesSmallColimits.{u} f := fun h ↦
    not_isInitial_terminalVertex ((preservesSmallColimits_const_iff _).1 @h)
  refine ⟨hf, fun h ↦ hf' ?_, hf'⟩
  exact (preservesSmallColimits_iff_isSmallKappaContinuous_and_kappaCompactObjects.{u, u + 1}
    (isKappaAccessibleQuasicategory_spaces hκ) admitsSmallColimits_spaces f).2 ⟨hf, h⟩

/-- The constant functor from spaces to spaces with value the empty space preserves small
colimits. -/
theorem preservesSmallColimits_const_empty :
    PreservesSmallColimits.{u} (SSet.const (spaces.ofKan emptySpace.{u}) :
      spaces.{u} ⟶ spaces.{u}) :=
  (preservesSmallColimits_const_iff _).2
    (spaces_initial_of_empty emptySpace.{u} isInitial_emptySpace)

end

end ColimitPreservationOnCompactsExamples
