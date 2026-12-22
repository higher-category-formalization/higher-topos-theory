module

public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.CoherentNerveEdge
public import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
# The coherent nerve of a strict enriched cocone

HTT Theorem 4.2.4.1 takes the extension of the original diagram to the
right cone determined by a supplied compatible family of legs. The mixed
hom maps in this construction are those legs. The join description follows
the shared construction `EnrichedOver.Fibers.cone`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd toUnit isTerminalTensorUnit)
open LeanFormalizations.Quasicategories (EnrichedJoin)
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u v

noncomputable section

variable {I : Type u} [Category.{v} I] [SimplicialCategory I]
  {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A supplied compatible family of legs of a strict enriched cocone. -/
structure StrictEnrichedCocone (F : EnrichedFunctor SSet.{v} I C) where
  pt : C
  leg (x : I) : 𝟙_ SSet.{v} ⟶ (F.obj x ⟶[SSet.{v}] pt)
  compatibility (x y : I) :
    (F.map x y ⊗ₘ leg y) ≫ eComp SSet.{v} (F.obj x) (F.obj y) pt = toUnit _ ≫ leg x

namespace StrictEnrichedCocone

variable {F : EnrichedFunctor SSet.{v} I C} (c : StrictEnrichedCocone F)

/-- Extend the original enriched diagram along the enriched join with a block
sent constantly to the apex. In mixed forward homs the map is the supplied leg. -/
@[expose] def extension (D : Type u) [EnrichedCategory SSet.{v} D] :
    EnrichedFunctor SSet.{v} (EnrichedJoin I D) C where
  obj := EnrichedJoin.descObj SSet.{v} F (constant SSet.{v} D c.pt)
  map x y := match x, y with
    | .left x, .left y => F.map x y
    | .left x, .right _ => c.leg x
    | .right _, .left _ => initial.to _
    | .right x, .right y => (constant SSet.{v} D c.pt).map x y
  map_id := by
    rintro (x | x)
    · exact F.map_id x
    · exact (constant SSet.{v} D c.pt).map_id x
  map_comp := by
    rintro (a | x) (b | y) (d | z)
    · exact F.map_comp a b d
    · exact (c.compatibility a b).symm
    · exact (IsInitial.ofStrict (snd _ _) initialIsInitial).hom_ext _ _
    · change toUnit _ ≫ c.leg a =
        (c.leg a ⊗ₘ (toUnit (y ⟶[SSet.{v}] z) ≫ eHomEquiv SSet.{v} (𝟙 c.pt))) ≫
          eComp SSet.{v} (F.obj a) c.pt c.pt
      simpa using (toUnit_eHomEquiv_tensorHom_comp_eComp (V := SSet.{v}) (X := 𝟙_ SSet.{v})
        (Y := (y ⟶[SSet.{v}] z)) ((eHomEquiv SSet.{v}).symm (c.leg a)) (𝟙 c.pt)).symm
    · exact (IsInitial.ofStrict (fst _ _) initialIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (fst _ _) initialIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (snd _ _) initialIsInitial).hom_ext _ _
    · exact (constant SSet.{v} D c.pt).map_comp x y z

/-- The extension records every leg at the actual mixed forward hom. -/
theorem extension_map_leg (D : Type u) [EnrichedCategory SSet.{v} D] (x : I) (d : D) :
    (c.extension D).map (.left x) (.right d) = c.leg x := rfl

/-- The left restriction of the extension is the supplied enriched diagram. -/
theorem inclLeft_comp_extension (D : Type u) [EnrichedCategory SSet.{v} D] :
    (EnrichedJoin.inclLeft SSet.{v} I D).comp SSet.{v} (c.extension D) = F := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  change (𝟙 _ ≫ F.map x y) ≫ 𝟙 _ = F.map x y
  simp

/-- The right restriction of the extension is the constant functor at the given apex. -/
theorem inclRight_comp_extension (D : Type u) [EnrichedCategory SSet.{v} D] :
    (EnrichedJoin.inclRight SSet.{v} I D).comp SSet.{v} (c.extension D) =
      constant SSet.{v} D c.pt := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  change (𝟙 _ ≫ (constant SSet.{v} D c.pt).map x y) ≫ 𝟙 _ =
    (constant SSet.{v} D c.pt).map x y
  simp

section Postcomposition

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- Postcompose both the underlying diagram and the supplied legs. -/
@[expose] def postcompose (G : EnrichedFunctor SSet.{v} C D) :
    StrictEnrichedCocone (F.comp SSet.{v} G) where
  pt := G.obj c.pt
  leg x := c.leg x ≫ G.map (F.obj x) c.pt
  compatibility x y := by
    change (((F.map x y ≫ G.map (F.obj x) (F.obj y)) ⊗ₘ
      (c.leg y ≫ G.map (F.obj y) c.pt)) ≫
      eComp SSet.{v} (G.obj (F.obj x)) (G.obj (F.obj y)) (G.obj c.pt)) =
      toUnit _ ≫ c.leg x ≫ G.map (F.obj x) c.pt
    rw [← tensorHom_comp_tensorHom_assoc, ← G.map_comp, ← Category.assoc, c.compatibility,
      Category.assoc]

/-- Postcomposition of the enriched join extension maps every original leg
through the supplied enriched functor. -/
theorem extension_postcompose (G : EnrichedFunctor SSet.{v} C D)
    (E : Type u) [EnrichedCategory SSet.{v} E] :
    (c.postcompose G).extension E = (c.extension E).comp SSet.{v} G := by
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) fun x y ↦ ?_
  · cases x <;> rfl
  · rcases x with x | x <;> rcases y with y | y
    · exact Category.comp_id _
    · exact Category.comp_id _
    · exact initialIsInitial.hom_ext _ _
    · change (toUnit _ ≫ eHomEquiv SSet.{v} (𝟙 (G.obj c.pt))) ≫ 𝟙 _ =
        ((toUnit _ ≫ eHomEquiv SSet.{v} (𝟙 c.pt)) ≫ G.map c.pt c.pt)
      simp only [Category.comp_id, Category.assoc, eHomEquiv_id, G.map_id]

end Postcomposition

private abbrev ApexPoint :=
  @ForgetEnrichment SSet.{v} _ _ PUnit.{u + 1} (EnrichedModel.pointEnrichment SSet.{v})

private def nerveApexIsTerminal : IsTerminal (SimplicialNerve (ApexPoint.{u,v})) := by
  apply Functor.isTerminal
  intro n
  refine (Types.isTerminalEquivUnique _).symm ?_
  let pt : ApexPoint.{u,v} := (PUnit.unit : PUnit.{u + 1})
  refine {
    default := constant SSet.{v} _ pt
    uniq := fun G ↦ ?_ }
  refine EnrichedFunctor.ext SSet.{v} (fun x ↦ ?_) fun x y ↦ ?_
  · exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  · exact isTerminalTensorUnit.hom_ext _ _

private def nerveApexIso : (Δ[0] : SSet.{max u v}) ≅ SimplicialNerve (ApexPoint.{u,v}) :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso nerveApexIsTerminal

private theorem simplicialNerveMap_comp {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (f : EnrichedFunctor SSet.{v} I D) (g : EnrichedFunctor SSet.{v} D C) :
    SimplicialNerve.map f ≫ SimplicialNerve.map g = SimplicialNerve.map (f.comp SSet.{v} g) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun a b ↦ ?_
  exact (Category.comp_id _).trans (Category.assoc (x.map a b) (f.map _ _) (g.map _ _))

/-- The ordinary thin right cone on the actual coherent nerve diagram of `F`,
constructed using the enriched join extension of the supplied strict legs. -/
def nerve : simplicialRightCone (SimplicialNerve I) ⟶ SimplicialNerve C :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ nerveApexIso.{u,v}.hom) ≫
    (simplicialNerveJoinIso I (ApexPoint.{u,v})).inv ≫
      SimplicialNerve.map (C := ForgetEnrichment SSet.{v} (EnrichedJoin I (ApexPoint.{u,v})))
        (c.extension (ApexPoint.{u,v}))

set_option backward.isDefEq.respectTransparency false in
/-- The base of the thin right cone is the nerve of the original `F`. -/
@[reassoc]
theorem nerve_base : simplicialRightConeDiagram.app (SimplicialNerve I) ≫ c.nerve =
    SimplicialNerve.map F := by
  change simplicialJoinInl (SimplicialNerve I) (Δ[0] : SSet.{max u v}) ≫
      (simplicialJoinBifunctor.map (𝟙 (SimplicialNerve I) ×ₘ nerveApexIso.{u,v}.hom) ≫
        (simplicialNerveJoinIso I (ApexPoint.{u,v})).inv ≫
        SimplicialNerve.map (C := ForgetEnrichment SSet.{v} (EnrichedJoin I (ApexPoint.{u,v})))
          (c.extension (ApexPoint.{u,v}))) = SimplicialNerve.map F
  have a : simplicialJoinInl (SimplicialNerve I) (SimplicialNerve (ApexPoint.{u,v})) ≫
      (simplicialNerveJoinIso I (ApexPoint.{u,v})).inv =
      SimplicialNerve.map (C := I) (D := ForgetEnrichment SSet.{v} (EnrichedJoin I (ApexPoint.{u,v})))
        (EnrichedJoin.inclLeft SSet.{v} I (ApexPoint.{u,v})) :=
    LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inl I (ApexPoint.{u,v})
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc, a,
    simplicialNerveMap_comp, inclLeft_comp_extension]

set_option backward.isDefEq.respectTransparency false in
/-- The apex of the thin right cone is the vertex associated to the original
strict apex object. -/
@[reassoc]
theorem nerve_apex : simplicialRightConePoint.app (SimplicialNerve I) ≫ c.nerve =
    (SSet.yonedaEquiv).symm ((simplicialNerveVertexEquiv C).symm c.pt) := by
  change simplicialJoinInr (SimplicialNerve I) (Δ[0] : SSet.{max u v}) ≫
      (simplicialJoinBifunctor.map (𝟙 (SimplicialNerve I) ×ₘ nerveApexIso.{u,v}.hom) ≫
        (simplicialNerveJoinIso I (ApexPoint.{u,v})).inv ≫
        SimplicialNerve.map (C := ForgetEnrichment SSet.{v} (EnrichedJoin I (ApexPoint.{u,v})))
          (c.extension (ApexPoint.{u,v}))) = _
  have a : simplicialJoinInr (SimplicialNerve I) (SimplicialNerve (ApexPoint.{u,v})) ≫
      (simplicialNerveJoinIso I (ApexPoint.{u,v})).inv =
      SimplicialNerve.map (C := ApexPoint.{u,v})
        (D := ForgetEnrichment SSet.{v} (EnrichedJoin I (ApexPoint.{u,v})))
        (EnrichedJoin.inclRight SSet.{v} I (ApexPoint.{u,v})) :=
    LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inr I (ApexPoint.{u,v})
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _) _, a, simplicialNerveMap_comp, inclRight_comp_extension]
  apply SSet.yonedaEquiv.injective
  apply (simplicialNerveVertexEquiv C).injective
  rfl

/-- The actual right cone commutes with postcomposition, including the
distinguished cone vertex and all the given legs. -/
@[reassoc]
theorem nerve_postcompose {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (G : EnrichedFunctor SSet.{v} C D) : (c.postcompose G).nerve = c.nerve ≫ SimplicialNerve.map G := by
  let l := simplicialJoinBifunctor.map (𝟙 (SimplicialNerve I) ×ₘ nerveApexIso.{u,v}.hom)
  let r := (simplicialNerveJoinIso I (ApexPoint.{u,v})).inv
  let S := ForgetEnrichment SSet.{v} (EnrichedJoin I (ApexPoint.{u,v}))
  let f : EnrichedFunctor SSet.{v} S C := c.extension (ApexPoint.{u,v})
  let g : EnrichedFunctor SSet.{v} S D := (c.postcompose G).extension (ApexPoint.{u,v})
  change l ≫ r ≫ SimplicialNerve.map g = (l ≫ r ≫ SimplicialNerve.map f) ≫ SimplicialNerve.map G
  rw [Category.assoc, Category.assoc, simplicialNerveMap_comp]
  exact congrArg (fun q : EnrichedFunctor SSet.{v} S D ↦ l ≫ r ≫ SimplicialNerve.map q)
    (c.extension_postcompose G _)

section EdgeDetection

variable {J : Type u} [SmallCategory J] [SimplicialCategory J]
  {A : Type u} [SmallCategory A] [SimplicialCategory A]
  {G : EnrichedFunctor SSet.{u} J A}

set_option backward.isDefEq.respectTransparency false in
/-- An equality of the actual coherent nerve cones implies equality of the
prescribed leg at each index, after the forced identification of the apices. -/
theorem leg_heq_of_nerve_eq {c d : StrictEnrichedCocone G} (h : c.nerve = d.nerve) (x : J) :
    HEq (c.leg x) (d.leg x) := by
  have hp : c.pt = d.pt := by
    have he := congrArg (fun q ↦ simplicialRightConePoint.app (SimplicialNerve J) ≫ q) h
    rw [c.nerve_apex, d.nerve_apex] at he
    exact (simplicialNerveVertexEquiv A).symm.injective (SSet.yonedaEquiv.symm.injective he)
  rcases c with ⟨p, η, hη⟩
  rcases d with ⟨q, θ, hθ⟩
  obtain rfl : p = q := hp
  let D : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} (EnrichedJoin J (ApexPoint.{u,u}))
  let E : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} A
  let H : D ⟶ E := (StrictEnrichedCocone.mk p η hη).extension (ApexPoint.{u,u})
  let K : D ⟶ E := (StrictEnrichedCocone.mk p θ hθ).extension (ApexPoint.{u,u})
  let l := simplicialJoinBifunctor.map (𝟙 (SimplicialNerve J) ×ₘ nerveApexIso.{u,u}.hom)
  let r := (simplicialNerveJoinIso J (ApexPoint.{u,u})).inv
  change l ≫ r ≫ simplicialNerveFunctor.map H = l ≫ r ≫ simplicialNerveFunctor.map K at h
  let : IsIso l := by
    change IsIso (simplicialJoinBifunctor.mapIso ((Iso.refl (SimplicialNerve J)).prod nerveApexIso)).hom
    infer_instance
  have he := (cancel_epi r).1 ((cancel_epi l).1 h)
  let a : D := EnrichedJoin.left x
  let b : D := EnrichedJoin.right (PUnit.unit : PUnit.{u+1})
  let e : CoherentNerveEdge a b := (coherentNerveEdgeEquiv a b).symm (PUnit.unit : (a ⟶[SSet.{u}] b) _⦋0⦌)
  have e' : e.map H = e.map K := Subtype.ext (congrArg (e.val ≫ ·) he)
  have hH := coherentNerveEdgeEquiv_naturality H e
  have hK := coherentNerveEdgeEquiv_naturality K e
  have eq := hH.symm.trans ((congrArg (coherentNerveEdgeEquiv (C := E) (H.obj a) (H.obj b)) e').trans hK)
  change (η x).app _ _ = (θ x).app _ _ at eq
  apply heq_of_eq
  apply (SSet.unitHomEquiv _).injective
  exact eq

end EdgeDetection

end StrictEnrichedCocone

end

end HigherToposTheory
