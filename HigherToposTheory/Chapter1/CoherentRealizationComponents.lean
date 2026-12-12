module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Ordinary components of coherent realization

[HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
tests essential surjectivity via the ordinary homotopy category. For an arbitrary simplicial
set this is computed by applying the component category to coherent realization
([Definition 1.1.5.14, p. 25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)).

We compare this composite with Mathlib's left adjoint to the ordinary nerve
([Proposition 1.2.3.1, pp. 28–29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=46)).
Both preserve colimits and agree on the standard simplices. The key calculation is
the coequalizer in Cat of the two restrictions from degree one to degree zero.
Only finite ordinals enter the comparison with coherent realization. The result
for the components of an arbitrary linear order's thickening concerns that
thickening itself, without identifying it with a realization.
-/

public section

open CategoryTheory Limits SSet Opposite
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u

namespace HigherToposTheory
noncomputable section

/-- Taking components of all hom simplicial sets as a functor on small simplicial categories. -/
@[expose] def simplicialComponentFunctor : SmallSimplicialCategory.{u} ⥤ Cat.{u, u} where
  obj C := Cat.of (ComponentCategory.{u} C)
  map F := (componentFunctor F).toCatHom
  map_id _ := Cat.Hom.ext componentFunctor_id
  map_comp F G := Cat.Hom.ext (componentFunctor_comp F G)

section Coequalizer

variable (C : SmallSimplicialCategory.{u})

/-- Send a hom vertex to its component, fixing every object. -/
@[expose] def componentProjection : degreeCat C (op ⦋0⦌) ⥤ ComponentCategory.{u} C where
  obj x := of (show C from x)
  map {x y} f := homMk (x := (show C from x)) (y := (show C from y)) f
  map_id x := homMk_id (show C from x)
  map_comp {x y z} f g :=
    (homMk_comp (x := (show C from x)) (y := (show C from y)) (z := (show C from z)) f g).symm

/-- Restriction to one endpoint on the ordinary degree categories. -/
abbrev componentFace (i : Fin 2) : degreeCat C (op ⦋1⦌) ⟶ degreeCat C (op ⦋0⦌) :=
  (degreeRestriction C (SimplexCategory.δ i).op).toCatHom

/-- The two ends of an edge represent the same arrow. -/
@[expose] def componentCofork : Cofork (componentFace C 1) (componentFace C 0) :=
  Cofork.ofπ (componentProjection C).toCatHom (by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact π₀.sound (Edge.mk' (X := (show C from x) ⟶[SSet.{u}] (show C from y)) f))

private theorem cofork_eq (s : Cofork (componentFace C 1) (componentFace C 0))
    {x y : C} {f g : (x ⟶[SSet.{u}] y) _⦋0⦌} (e : Edge f g) :
    s.π.toFunctor.map (X := x) (Y := y) f = s.π.toFunctor.map (X := x) (Y := y) g := by
  have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor s.condition)
    (X := x) (Y := y) e.edge
  simpa only [← e.src_eq, ← e.tgt_eq, eqToHom_refl, Category.id_comp, Category.comp_id] using! h

private def componentMap (s : Cofork (componentFace C 1) (componentFace C 0)) (x y : C) :
    (of.{u} x ⟶ of.{u} y) → (s.π.toFunctor.obj x ⟶ s.π.toFunctor.obj y) :=
  π₀.lift (X := x ⟶[SSet.{u}] y) (fun f ↦ s.π.toFunctor.map (X := x) (Y := y) f)
    (fun _ _ e ↦ cofork_eq C s e)

private def componentDesc (s : Cofork (componentFace C 1) (componentFace C 0)) :
    ComponentCategory.{u} C ⥤ s.pt where
  obj x := s.π.toFunctor.obj x
  map {x y} a := componentMap C s x y a
  map_id x := (congrArg (componentMap C s x x) (homMk_id (show C from x)).symm).trans
    (s.π.toFunctor.map_id x)
  map_comp {x y z} a b := by
    obtain ⟨f, rfl⟩ := homMk_surjective (show C from x) (show C from y) a
    obtain ⟨g, rfl⟩ := homMk_surjective (show C from y) (show C from z) b
    exact (congrArg (componentMap C s x z) (homMk_comp f g)).trans
      (s.π.toFunctor.map_comp (X := x) (Y := y) (Z := z) f g)

/-- The ordinary component category is the coequalizer in Cat of the two endpoint functors. -/
def componentCoforkIsColimit : IsColimit (componentCofork C) :=
  Cofork.IsColimit.mk _ (fun s ↦ (componentDesc C s).toCatHom) (fun _ ↦ rfl) (by
    intro s m hm
    have h := congrArg Cat.Hom.toFunctor hm
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x ↦ Functor.congr_obj h x) ?_
    intro x y a
    obtain ⟨f, rfl⟩ := homMk_surjective (show C from x) (show C from y) a
    exact Functor.congr_hom h (X := x) (Y := y) f)

theorem componentCofork_π : (componentCofork C).π = (componentProjection C).toCatHom := rfl

private abbrev edgeRestriction : WalkingParallelPair ⥤ SimplexCategoryᵒᵖ :=
  parallelPair (SimplexCategory.δ (1 : Fin 2)).op (SimplexCategory.δ (0 : Fin 2)).op

private abbrev edgePairs : SmallSimplicialCategory.{u} ⥤ WalkingParallelPair ⥤ Cat.{u, u} :=
  degreewiseCategories ⋙ (Functor.whiskeringLeft _ _ _).obj edgeRestriction

private def edgePairsIso : edgePairs.obj C ≅ parallelPair (componentFace C 1) (componentFace C 0) :=
  diagramIsoParallelPair _

private def componentColimitIso :
    colimit (edgePairs.obj C) ≅ simplicialComponentFunctor.obj C :=
  HasColimit.isoOfNatIso (edgePairsIso C) ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (componentCoforkIsColimit C)

private theorem componentColimitIso_one :
    colimit.ι (edgePairs.obj C) .one ≫ (componentColimitIso C).hom =
      (componentProjection C).toCatHom := by
  let e := edgePairsIso C
  let p := colimit.isColimit (parallelPair (componentFace C 1) (componentFace C 0))
  let q := componentCoforkIsColimit C
  change colimit.ι (edgePairs.obj C) .one ≫ (HasColimit.isoOfNatIso e).hom ≫
    (p.coconePointUniqueUpToIso q).hom = _
  rw [HasColimit.ι_isoOfNatIso_hom_assoc]
  exact (congrArg ((e.hom.app .one) ≫ ·)
    (p.comp_coconePointUniqueUpToIso_hom q .one)).trans (Category.id_comp _)

private def componentFunctorIso :
    edgePairs.{u} ⋙ colim ≅ simplicialComponentFunctor.{u} :=
  NatIso.ofComponents componentColimitIso (by
    intro C D F
    change colim.map (edgePairs.map F) ≫ (componentColimitIso D).hom =
      (componentColimitIso C).hom ≫ simplicialComponentFunctor.map F
    have h : colimit.ι (edgePairs.obj C) .one ≫ colim.map (edgePairs.map F) ≫
        (componentColimitIso D).hom =
        colimit.ι (edgePairs.obj C) .one ≫
          (componentColimitIso C).hom ≫ simplicialComponentFunctor.map F := by
      rw [← Category.assoc, colimit.ι_map, Category.assoc, componentColimitIso_one,
        ← Category.assoc, componentColimitIso_one]
      rfl
    apply colimit.hom_ext
    rintro (_ | _)
    · rw [← colimit.w (edgePairs.obj C) WalkingParallelPairHom.left, Category.assoc,
        Category.assoc, h]
    · exact h)

/-- The component category functor preserves small colimits. -/
instance simplicialComponentFunctor_preservesColimits :
    PreservesColimits simplicialComponentFunctor.{u} :=
  preservesColimits_of_natIso componentFunctorIso

end Coequalizer

section Ordinals

variable {J : Type u} [LinearOrder J]

private theorem pathComponent (i j : J) (p : SimplicialThickening.Path i j) :
    π₀.mk (X := nerve (SimplicialThickening.Path i j)) (nerveEquiv.symm p) =
      π₀.mk (nerveEquiv.symm (thickeningEndpointPath i j p.le)) := by
  symm
  apply π₀.sound
  apply nerve.edgeMk
  exact InducedCategory.homMk
    (homOfLE (Set.insert_subset p.left (Set.singleton_subset_iff.mpr p.right)))

private theorem thickeningThin (x y : SimplicialThickening J) :
    Subsingleton (of.{u} x ⟶ of.{u} y) := by
  change Subsingleton (π₀ (nerve (SimplicialThickening.Path x.as y.as)))
  constructor
  intro a b
  obtain ⟨f, rfl⟩ := π₀.mk_surjective a
  obtain ⟨g, rfl⟩ := π₀.mk_surjective b
  obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective f
  obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective g
  exact (pathComponent _ _ p).trans (pathComponent _ _ q).symm

private theorem le_of_component (x y : SimplicialThickening J) (f : of.{u} x ⟶ of.{u} y) :
    x.as ≤ y.as := by
  obtain ⟨v, _⟩ := homMk_surjective x y f
  exact SimplicialThickening.Path.le (show SimplicialThickening.Path x.as y.as from v.obj 0)

private def thickeningToOrder (J : Type u) [LinearOrder J] :
    ComponentCategory.{u} (SimplicialThickening J) ⥤ J where
  obj x := (show SimplicialThickening J from x).as
  map {x y} f := homOfLE (le_of_component (J := J) x y f)

private def orderToThickening (J : Type u) [LinearOrder J] :
    J ⥤ ComponentCategory.{u} (SimplicialThickening J) where
  obj x := of (SimplicialThickening.mk x)
  map {x y} f := homMk (x := SimplicialThickening.mk x) (y := SimplicialThickening.mk y)
    (nerveEquiv.symm (thickeningEndpointPath x y (leOfHom f)))
  map_id x := (thickeningThin (J := J) ⟨x⟩ ⟨x⟩).elim _ _
  map_comp {x _ z} _ _ := (thickeningThin (J := J) ⟨x⟩ ⟨z⟩).elim _ _

private theorem orderHomThin (A : Type u) [LinearOrder A] (x y : Cat.of A) :
    Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton ((show A from x) ⟶ (show A from y)))

/-- The component category of the thickening of a linear order is that linear order. -/
def thickeningComponentsIso (J : Type u) [LinearOrder J] :
    Cat.of (ComponentCategory.{u} (SimplicialThickening J)) ≅ Cat.of J where
  hom := (thickeningToOrder J).toCatHom
  inv := (orderToThickening J).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y _
    exact (thickeningThin (J := J) x y).elim _ _
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intros
    exact (orderHomThin J _ _).elim _ _

/-- An object of a thickening maps to its original label. -/
theorem thickeningComponentsIso_hom_obj (x : SimplicialThickening J) :
    (thickeningComponentsIso J).hom.toFunctor.obj (of.{u} x) = x.as := by
  unfold thickeningComponentsIso
  rfl

private abbrev ordinals : SimplexCategory ⥤ Cat.{u, u} where
  obj n := Cat.of (ULift.{u} (Fin (n.len + 1)))
  map f := f.toOrderHom.uliftMap.monotone.functor.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

private def thickeningComponentsNatIso :
    cosimplicialThickening.{u} ⋙ simplicialComponentFunctor ≅ ordinals.{u} :=
  NatIso.ofComponents (fun n ↦ thickeningComponentsIso (ULift.{u} (Fin (n.len + 1)))) (by
    intro m n f
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intros
    exact (orderHomThin (ULift.{u} (Fin (n.len + 1))) _ _).elim _ _)

private def standardNerveIso :
    stdSimplex.{u} ≅ ordinals.{u} ⋙ nerveFunctor :=
  NatIso.ofComponents (fun n ↦ stdSimplex.isoNerve n.len) (by
    intro m n f
    refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    rfl)

private def realizedStandardIso :
    stdSimplex.{u} ⋙ coherentRealization ⋙ simplicialComponentFunctor ≅ ordinals.{u} :=
  (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight coherentRealizationStdSimplexIso
      simplicialComponentFunctor ≪≫ thickeningComponentsNatIso

private def ordinaryStandardIso :
    stdSimplex.{u} ⋙ hoFunctor ≅ ordinals.{u} :=
  CategoryTheory.Functor.isoWhiskerRight standardNerveIso hoFunctor ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft ordinals nerveFunctorCompHoFunctorIso ≪≫
    CategoryTheory.Functor.rightUnitor _

private theorem ordinalExtension {L : SSet.{u} ⥤ Cat.{u, u}} [PreservesColimits L]
    (e : stdSimplex ⋙ L ≅ ordinals.{u}) : L.IsLeftKanExtension e.inv := by
  let : PreservesColimitsOfSize.{0, u} L := preservesColimitsOfSize_shrink.{u, u, 0, u} L
  let : HasColimitsOfSize.{0, u} Cat.{u, u} := hasColimitsOfSizeShrink.{0, u, u, u} _
  exact Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits e

/-- On every simplicial set, the component category of the actual coherent realization
is naturally isomorphic to Mathlib's ordinary homotopy category. -/
def coherentRealizationComponentsIso :
    coherentRealization.{u} ⋙ simplicialComponentFunctor ≅ hoFunctor := by
  letI := ordinalExtension realizedStandardIso.{u}
  letI := ordinalExtension ordinaryStandardIso.{u}
  exact CategoryTheory.Functor.leftKanExtensionUnique _ realizedStandardIso.{u}.inv _
    ordinaryStandardIso.{u}.inv

/-- The comparison commutes with the ordinary action of every map. -/
theorem coherentRealizationComponentsIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    componentFunctor (coherentRealization.map f) ⋙
        (coherentRealizationComponentsIso.hom.app Y).toFunctor =
      (coherentRealizationComponentsIso.hom.app X).toFunctor ⋙ mapHomotopyCategory f :=
  congrArg Cat.Hom.toFunctor (coherentRealizationComponentsIso.hom.naturality f)

end Ordinals

/-- The comparison fixes vertex labels under the Book's existing object identification. -/
theorem coherentRealizationComponentsIso_vertex {X : SSet.{u}} (x : X _⦋0⦌) :
    (coherentRealizationComponentsIso.hom.app X).toFunctor.obj
      (of.{u} (coherentRealizationObjectsIso.inv.app X x)) = HomotopyCategory.mk x := by
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hp : p.app _ v = x := SSet.yonedaEquiv.apply_symm_apply x
  let a := coherentRealizationObjectsIso.inv.app Δ[0] v
  have hv : (coherentRealization.map p).obj a =
      coherentRealizationObjectsIso.inv.app X (p.app _ v) :=
    (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv.naturality p) v).symm
  have ha := hv.trans (congrArg (coherentRealizationObjectsIso.inv.app X) hp)
  have h₀ : (coherentRealizationComponentsIso.hom.app Δ[0]).toFunctor.obj (of.{u} a) =
      HomotopyCategory.mk v := Subsingleton.elim (α := (Δ[0] : SSet.{u}).HomotopyCategory) _ _
  exact (congrArg (fun b ↦ (coherentRealizationComponentsIso.hom.app X).toFunctor.obj (of.{u} b))
    ha.symm).trans ((Functor.congr_obj (coherentRealizationComponentsIso_naturality p)
      (of.{u} a)).trans ((congrArg (mapHomotopyCategory p).obj h₀).trans
        (congrArg HomotopyCategory.mk hp)))

private theorem essSurj_iff_of_square {A B C D : Type u}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    (F : A ⥤ B) (G : C ⥤ D) (e : A ≌ C) (d : B ≌ D)
    (h : F ⋙ d.functor = e.functor ⋙ G) :
    F.EssSurj ↔ G.EssSurj := by
  constructor
  · intro hf
    have he : (e.functor ⋙ G).EssSurj := h ▸ Functor.essSurj_comp F d.functor
    constructor
    intro y
    obtain ⟨x, i⟩ := he.mem_essImage y
    exact ⟨e.functor.obj x, i⟩
  · intro hg
    have : (F ⋙ d.functor).EssSurj := h.symm ▸ Functor.essSurj_comp e.functor G
    exact Functor.essSurj_of_comp_fully_faithful F d.functor

/-- HTT Definition 1.2.10.1 for essential surjectivity of maps of arbitrary simplicial sets.
The coherent-realization test agrees with the ordinary functor on homotopy categories. -/
theorem coherentRealization_isEssentiallySurjective_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    SimplicialFunctor.IsEssentiallySurjective (coherentRealization.map f) ↔
      (mapHomotopyCategory f).EssSurj :=
  essSurj_iff_of_square (componentFunctor (coherentRealization.map f)) (mapHomotopyCategory f)
    (Cat.equivOfIso (coherentRealizationComponentsIso.app X))
    (Cat.equivOfIso (coherentRealizationComponentsIso.app Y))
    (coherentRealizationComponentsIso_naturality f)

end
end HigherToposTheory
