module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCocompleteness
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalization

/-!
# Universe-lifting change of base for enriched categories

For a lax monoidal functor `J : S ⥤ S'` from a `w`-enriched base category `S` to a
`max w v`-enriched base category `S'`, `changeBaseLift J` lifts the object type by `ULift.{v, w}`
and applies `J` to every enriched hom object:
`EnrichedCat.{w, u, w} S ⥤ EnrichedCat.{max w v, u', max w v} S'`.

When `J` is strong monoidal (`[J.Monoidal]`) and preserves `w`-small colimits, `changeBaseLift J`
preserves all `w`-small coproducts, all coequalizers, and hence all `w`-small colimits
(`preservesColimitsOfSize_changeBaseLift`). In particular, it commutes canonically with the
enriched localization of HTT Notation A.3.5.1 (`changeBaseLift_enrichedLocalizationIso`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w v u u'

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

section Definition

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S'] (J : S ⥤ S') [J.LaxMonoidal]

/-- Transport an `S`-enrichment on `X : Type w` along a lax monoidal functor `J : S ⥤ S'` to an
`S'`-enrichment on `ULift.{v, w} X`. -/
@[instance_reducible]
def liftTransportEnrichment (C : EnrichedCat.{w, u, w} S) :
    EnrichedCategory S' (ULift.{v, w} C) where
  Hom x y := J.obj (x.down ⟶[S] y.down)
  id x := ε J ≫ J.map (eId S x.down)
  comp x y z := μ J _ _ ≫ J.map (eComp S x.down y.down z.down)
  id_comp x y := by
    rw [comp_whiskerRight_assoc, μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc,
      ← J.map_comp, ← J.map_comp, e_id_comp, J.map_id]
  comp_id x y := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc,
      Functor.LaxMonoidal.right_unitality_inv_assoc, ← J.map_comp, ← J.map_comp,
      e_comp_id, J.map_id]
  assoc a b c d := by
    rw [comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      μ_natural_left_assoc, μ_natural_right_assoc, ← Functor.LaxMonoidal.associativity_inv_assoc,
      ← J.map_comp, ← J.map_comp, ← J.map_comp, e_assoc]

/-- Apply a lax monoidal functor `J : S ⥤ S'` to hom objects while lifting the object type by
`ULift.{v, w}`. -/
def changeBaseLift : EnrichedCat.{w, u, w} S ⥤ EnrichedCat.{max w v, u', max w v} S' where
  obj C := @EnrichedCat.of S' _ _ (ULift.{v, w} C) (liftTransportEnrichment J C)
  map {C D} F :=
    { obj := fun x ↦ ULift.up (F.obj x.down)
      map := fun x y ↦ J.map (F.map x.down y.down)
      map_id := fun x ↦ by
        change (ε J ≫ J.map (eId S x.down)) ≫ J.map (F.map x.down x.down) =
          ε J ≫ J.map (eId S (F.obj x.down))
        rw [Category.assoc, ← J.map_comp, F.map_id]
      map_comp := fun x y z ↦ by
        change (μ J _ _ ≫ J.map (eComp S x.down y.down z.down)) ≫ J.map (F.map x.down z.down) =
          (J.map (F.map x.down y.down) ⊗ₘ J.map (F.map y.down z.down)) ≫
            μ J _ _ ≫ J.map (eComp S (F.obj x.down) (F.obj y.down) (F.obj z.down))
        rw [Category.assoc, ← J.map_comp, F.map_comp, J.map_comp, ← μ_natural_assoc] }
  map_id C := by
    refine EnrichedFunctor.ext S' (fun _ ↦ rfl) (fun x y ↦ ?_)
    change J.map (𝟙 (x.down ⟶[S] y.down)) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, J.map_id]
  map_comp {C D E} F G := by
    refine EnrichedFunctor.ext S' (fun _ ↦ rfl) (fun x y ↦ ?_)
    change J.map (F.map x.down y.down ≫ G.map (F.obj x.down) (F.obj y.down)) ≫ 𝟙 _ =
      J.map (F.map x.down y.down) ≫ J.map (G.map (F.obj x.down) (F.obj y.down))
    rw [Category.comp_id, J.map_comp]

end Definition

/-! ### Preservation of `w`-small coproducts -/

section Coproducts

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  [HasInitial S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  (J : S ⥤ S') [J.LaxMonoidal] [PreservesColimit (Functor.empty.{0} S) J]

open EnrichedCoproducts

private def coprodDescMap {I : Type w} (C : I → EnrichedCat.{w, u, w} S)
    (s : Cocone (Discrete.functor C ⋙ changeBaseLift.{w, v} J))
    (x y : ULift.{v, w} (obj C)) :
    J.obj (hom C x.down y.down) ⟶
      ((s.ι.app ⟨x.down.1⟩).obj (ULift.up x.down.2) ⟶[S']
        (s.ι.app ⟨y.down.1⟩).obj (ULift.up y.down.2)) := by
  classical
  rcases x with ⟨⟨i, a⟩⟩
  rcases y with ⟨⟨j, b⟩⟩
  by_cases h : i = j
  · subst j
    exact J.map (eqToHom (hom_same C i a b)) ≫ (s.ι.app ⟨i⟩).map (ULift.up a) (ULift.up b)
  · exact ((homInitial C a b h).isInitialObj J _).to _

omit [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)] in
private theorem coprodDescMap_same {I : Type w} (C : I → EnrichedCat.{w, u, w} S)
    (s : Cocone (Discrete.functor C ⋙ changeBaseLift.{w, v} J))
    (i : I) (a b : C i) :
    coprodDescMap J C s ⟨⟨i, a⟩⟩ ⟨⟨i, b⟩⟩ =
      J.map (eqToHom (hom_same C i a b)) ≫ (s.ι.app ⟨i⟩).map (ULift.up a) (ULift.up b) := by
  simp [coprodDescMap]

/-- `changeBaseLift J` sends the explicit coproduct cofan of `EnrichedCoproducts` to a colimit
cofan in `EnrichedCat S'`, whenever `J` preserves the initial object. -/
private def changeBaseLift_cofanIsColimit {I : Type w} (C : I → EnrichedCat.{w, u, w} S) :
    IsColimit ((changeBaseLift.{w, v} J).mapCocone (Cofan.mk (obj C) (ι C))) := by
  have hinit : ∀ {i j : I} (a : C i) (b : C j) (h : i ≠ j),
      IsInitial (J.obj (hom C ⟨i, a⟩ ⟨j, b⟩)) := fun a b h ↦
    (homInitial C a b h).isInitialObj J _
  refine
    { desc := fun s ↦ ?_
      fac := fun s j ↦ ?_
      uniq := fun s m hm ↦ ?_ }
  · refine
      { obj := fun x ↦ (s.ι.app ⟨x.down.1⟩).obj (ULift.up x.down.2)
        map := coprodDescMap J C s
        map_id := fun x ↦ ?_
        map_comp := fun x y z ↦ ?_ }
    · rcases x with ⟨⟨i, a⟩⟩
      rw [coprodDescMap_same]
      change (ε J ≫ J.map (eId S a ≫ eqToHom (hom_same C i a a).symm)) ≫
        J.map (eqToHom (hom_same C i a a)) ≫ (s.ι.app ⟨i⟩).map (ULift.up a) (ULift.up a) = _
      rw [Category.assoc, ← J.map_comp_assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id, ← Category.assoc]
      exact (s.ι.app ⟨i⟩).map_id (ULift.up a)
    · rcases x with ⟨⟨i, a⟩⟩
      rcases y with ⟨⟨j, b⟩⟩
      rcases z with ⟨⟨k, c⟩⟩
      by_cases hij : i = j
      · subst j
        by_cases hik : i = k
        · subst k
          rw [coprodDescMap_same, coprodDescMap_same, coprodDescMap_same]
          change (μ J _ _ ≫ J.map (compose C ⟨i, a⟩ ⟨i, b⟩ ⟨i, c⟩)) ≫
            J.map (eqToHom (hom_same C i a c)) ≫ (s.ι.app ⟨i⟩).map (ULift.up a) (ULift.up c) = _
          rw [compose_same, Category.assoc, ← J.map_comp_assoc, Category.assoc, Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.comp_id, J.map_comp, Category.assoc,
            ← μ_natural_assoc]
          have hcomp := (s.ι.app ⟨i⟩).map_comp (ULift.up a) (ULift.up b) (ULift.up c)
          change (μ J _ _ ≫ J.map (eComp S a b c)) ≫ (s.ι.app ⟨i⟩).map _ _ =
            ((s.ι.app ⟨i⟩).map _ _ ⊗ₘ (s.ι.app ⟨i⟩).map _ _) ≫ eComp S' _ _ _ at hcomp
          rw [Category.assoc] at hcomp
          rw [hcomp, ← tensorHom_comp_tensorHom_assoc]
        · exact ((hinit b c hik).isInitialObj (tensorLeft _) _).hom_ext _ _
      · exact ((hinit a b hij).isInitialObj (tensorRight _) _).hom_ext _ _
  · rcases j with ⟨i⟩
    refine EnrichedFunctor.ext S' (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (J.map (eqToHom (hom_same C i x.down y.down).symm) ≫
      coprodDescMap J C s ⟨⟨i, x.down⟩⟩ ⟨⟨i, y.down⟩⟩) ≫ 𝟙 _ = _
    rw [Category.comp_id, coprodDescMap_same, ← J.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      J.map_id, Category.id_comp]
    rfl
  · have hobj : ∀ x : ULift.{v, w} (obj C),
        m.obj x = (s.ι.app ⟨x.down.1⟩).obj (ULift.up x.down.2) := fun x ↦
      congrArg (fun H : (changeBaseLift.{w, v} J).obj (C x.down.1) ⟶ s.pt ↦
        H.obj (ULift.up x.down.2)) (hm ⟨x.down.1⟩)
    refine EnrichedFunctor.ext S' hobj (fun x y ↦ ?_)
    rcases x with ⟨⟨i, a⟩⟩
    rcases y with ⟨⟨j, b⟩⟩
    by_cases h : i = j
    · subst j
      dsimp only
      rw [coprodDescMap_same]
      have hmi := hm ⟨i⟩
      have hmap := FilteredEnrichedColimits.mapHom_comp hmi (a := ULift.up a) (b := ULift.up b)
        rfl rfl (hobj ⟨⟨i, a⟩⟩) (hobj ⟨⟨i, b⟩⟩) rfl rfl
      simp only [FilteredEnrichedColimits.mapHom_rfl] at hmap
      change J.map (eqToHom (hom_same C i a b).symm) ≫
        (m.map ⟨⟨i, a⟩⟩ ⟨⟨i, b⟩⟩ ≫ eqToHom _) = (s.ι.app ⟨i⟩).map (ULift.up a) (ULift.up b) at hmap
      rw [← hmap, ← J.map_comp_assoc, eqToHom_trans, eqToHom_refl, J.map_id, Category.id_comp]
    · exact (hinit a b h).hom_ext _ _

/-- `changeBaseLift J` preserves `w`-small coproducts whenever `J` preserves the initial object. -/
theorem preservesCoproducts_changeBaseLift (I : Type w) :
    PreservesColimitsOfShape (Discrete I) (changeBaseLift.{w, v} J) := by
  constructor
  intro F
  let e : Discrete.functor (fun i ↦ F.obj ⟨i⟩) ≅ F := Discrete.natIso fun _ ↦ Iso.refl _
  suffices PreservesColimit (Discrete.functor (fun i ↦ F.obj ⟨i⟩)) (changeBaseLift.{w, v} J) from
    preservesColimit_of_iso_diagram (changeBaseLift.{w, v} J) e
  exact preservesColimit_of_preserves_colimit_cocone (cofanIsColimit (fun i ↦ F.obj ⟨i⟩))
    (changeBaseLift_cofanIsColimit J (fun i ↦ F.obj ⟨i⟩))

end Coproducts

/-! ### Preservation of coequalizers and all `w`-small colimits -/

section Coequalizers

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  [HasColimitsOfSize.{w, w} S]
  [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
  [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
  (J : S ⥤ S') [J.Monoidal] [PreservesColimitsOfSize.{w, w} J]

open EnrichedReflexiveCoequalizers EnrichedPresentations EnrichedFreePaths EnrichedCoequalizers

/-- Transport an `S`-enrichment on `X : Type w` along `J` to an `S'`-enrichment on `X`. -/
@[instance_reducible]
private def transportEnr {X : Type w} (E : EnrichedCategory S X) : EnrichedCategory S' X where
  Hom x y := J.obj (E.Hom x y)
  id x := ε J ≫ J.map (E.id x)
  comp x y z := μ J _ _ ≫ J.map (E.comp x y z)
  id_comp x y := by
    rw [comp_whiskerRight_assoc, μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc,
      ← J.map_comp, ← J.map_comp, E.id_comp, J.map_id]
  comp_id x y := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc,
      Functor.LaxMonoidal.right_unitality_inv_assoc, ← J.map_comp, ← J.map_comp,
      E.comp_id, J.map_id]
  assoc a b c d := by
    rw [comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      μ_natural_left_assoc, μ_natural_right_assoc, ← Functor.LaxMonoidal.associativity_inv_assoc,
      ← J.map_comp, ← J.map_comp, ← J.map_comp, E.assoc]

/-- Transport a morphism `Over` along `J`. -/
private def transportOver {X Y : Type w} {P : EnrichedCategory S X} {Q : EnrichedCategory S Y}
    {k : X → Y} (f : Over P Q k) : Over (transportEnr J P) (transportEnr J Q) k where
  map x y := J.map (f.map x y)
  id x := by
    change (ε J ≫ J.map (P.id x)) ≫ J.map (f.map x x) = ε J ≫ J.map (Q.id (k x))
    rw [Category.assoc, ← J.map_comp, f.id]
  comp x y z := by
    change (μ J _ _ ≫ J.map (P.comp x y z)) ≫ J.map (f.map x z) =
      (J.map (f.map x y) ⊗ₘ J.map (f.map y z)) ≫ μ J _ _ ≫ J.map (Q.comp (k x) (k y) (k z))
    rw [Category.assoc, ← J.map_comp, f.comp, J.map_comp, ← μ_natural_assoc]

/-- Word evaluation for extending a `J`-mapped graph into any `S'`-enriched category. -/
private def freeLiftWordMap {X : Type w} {G : Graph S X} {Y : Type (max w v)}
    {E : EnrichedCategory S' Y} {k : X → Y}
    (a : ∀ e : G.Edge, J.obj (G.label e) ⟶ E.Hom (k (G.src e)) (k (G.tgt e))) :
    ∀ {x y : X} (p : Path G x y), J.obj (word p) ⟶ E.Hom (k x) (k y)
  | x, _, .nil _ => η J ≫ E.id (k x)
  | _, _, .cons e p => δ J _ _ ≫ (a e ⊗ₘ freeLiftWordMap a p) ≫ E.comp _ _ _

/-- The image of a `w`-small free enriched category under a strong monoidal `J` preserving
`w`-small coproducts satisfies the free universal property into arbitrary `S'`-enriched categories
of object universe `max w v`. -/
private def freeLiftExtend {X : Type w} (G : Graph S X) {Y : Type (max w v)}
    {E : EnrichedCategory S' Y} {k : X → Y}
    (a : ∀ e : G.Edge, J.obj (G.label e) ⟶ E.Hom (k (G.src e)) (k (G.tgt e))) :
    Over (transportEnr J (EnrichedFreePaths.enrichment (G := G))) E k := by
  have hcol (x y : X) : IsColimit (Cofan.mk (J.obj (EnrichedFreePaths.hom (G := G) x y))
      (fun p : Path G x y ↦ J.map (EnrichedFreePaths.ι p))) :=
    isColimitCofanMkObjOfIsColimit J _ _ (coproductIsCoproduct (word (G := G) (x := x) (y := y)))
  let map (x y : X) : J.obj (EnrichedFreePaths.hom (G := G) x y) ⟶ E.Hom (k x) (k y) :=
    (hcol x y).desc (Cofan.mk _ fun p ↦ freeLiftWordMap J a p)
  have hmap_ι {x y : X} (p : Path G x y) :
      J.map (EnrichedFreePaths.ι p) ≫ map x y = freeLiftWordMap J a p :=
    (hcol x y).fac (Cofan.mk _ fun q ↦ freeLiftWordMap J a q) ⟨p⟩
  have hpre (e : G.Edge) (z : X) :
      J.map (EnrichedFreePaths.prepend (G := G) e z) ≫ map (G.src e) z =
        δ J _ _ ≫ (a e ⊗ₘ map (G.tgt e) z) ≫ E.comp (k (G.src e)) (k (G.tgt e)) (k z) := by
    have hlc : IsColimit (Cofan.mk (J.obj (G.label e ⊗ EnrichedFreePaths.hom (G := G) (G.tgt e) z))
        (fun q : Path G (G.tgt e) z ↦ J.map (G.label e ◁ EnrichedFreePaths.ι q))) :=
      isColimitCofanMkObjOfIsColimit J _ _ (EnrichedFreePaths.leftColimit (G.label e) (G.tgt e) z)
    apply hlc.hom_ext
    rintro ⟨q⟩
    change J.map (G.label e ◁ EnrichedFreePaths.ι q) ≫ _ =
      J.map (G.label e ◁ EnrichedFreePaths.ι q) ≫ _
    rw [← J.map_comp_assoc, EnrichedFreePaths.prepend_ι, hmap_ι]
    rw [← δ_natural_right_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, hmap_ι]
    rfl
  have hwordComp : ∀ {x y z : X} (p : Path G x y),
      J.map (EnrichedFreePaths.wordComp (G := G) (z := z) p) ≫ map x z =
        δ J _ _ ≫ (freeLiftWordMap J a p ⊗ₘ map y z) ≫ E.comp (k x) (k y) (k z) := by
    intro x y z p
    induction p with
    | nil x =>
      change J.map (λ_ _).hom ≫ map x z =
        δ J _ _ ≫ ((η J ≫ E.id (k x)) ⊗ₘ map x z) ≫ E.comp (k x) (k x) (k z)
      apply (cancel_epi (J.map (λ_ (EnrichedFreePaths.hom (G := G) x z)).inv)).1
      rw [← J.map_comp_assoc, Iso.inv_hom_id, J.map_id, Category.id_comp]
      have hsplit : ((η J ≫ E.id (k x)) ⊗ₘ map x z) =
          (η J ▷ J.obj (EnrichedFreePaths.hom (G := G) x z)) ≫
          (𝟙_ S' ◁ map x z) ≫ (E.id (k x) ▷ E.Hom (k x) (k z)) := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id]
      rw [hsplit, ← Category.assoc (δ J _ _), ← Category.assoc (J.map _),
        ← Functor.OplaxMonoidal.left_unitality_assoc, ← leftUnitor_inv_naturality_assoc]
      simp only [Category.assoc, E.id_comp, Category.comp_id]
    | @cons e y p ih =>
      change J.map ((α_ _ _ _).hom ≫ G.label e ◁ EnrichedFreePaths.wordComp p ≫
          EnrichedFreePaths.prepend e z) ≫ map (G.src e) z =
        δ J _ _ ≫ ((δ J _ _ ≫ (a e ⊗ₘ freeLiftWordMap J a p) ≫ E.comp _ _ _) ⊗ₘ map y z) ≫
          E.comp _ _ _
      rw [J.map_comp, J.map_comp, Category.assoc, Category.assoc, hpre,
        ← δ_natural_right_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, ih]
      have hmid : (a e ⊗ₘ (δ J (word p) (EnrichedFreePaths.hom (G := G) y z) ≫
          (freeLiftWordMap J a p ⊗ₘ map y z) ≫ E.comp (k (G.tgt e)) (k y) (k z))) =
          (J.obj (G.label e) ◁ δ J (word p) (EnrichedFreePaths.hom (G := G) y z)) ≫
          (a e ⊗ₘ (freeLiftWordMap J a p ⊗ₘ map y z)) ≫
          (E.Hom (k (G.src e)) (k (G.tgt e)) ◁ E.comp (k (G.tgt e)) (k y) (k z)) := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id]
      rw [hmid, Category.assoc, Category.assoc, ← E.assoc (k (G.src e)) (k (G.tgt e)) (k y) (k z)]
      rw [← Functor.OplaxMonoidal.associativity_assoc]
      congr 1
      rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc]
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]
  refine ⟨map, fun x ↦ ?_, fun x y z ↦ ?_⟩
  · change (ε J ≫ J.map (EnrichedFreePaths.unit G x)) ≫ map x x = E.id (k x)
    rw [Category.assoc, hmap_ι]
    change ε J ≫ η J ≫ E.id (k x) = E.id (k x)
    rw [Functor.Monoidal.ε_η_assoc]
  · have hrc : IsColimit (Cofan.mk (J.obj (EnrichedFreePaths.hom (G := G) x y ⊗
        EnrichedFreePaths.hom (G := G) y z))
        (fun p : Path G x y ↦ J.map (EnrichedFreePaths.ι p ▷ EnrichedFreePaths.hom (G := G) y z))) :=
      isColimitCofanMkObjOfIsColimit J _ _
        (EnrichedFreePaths.rightColimit x y (EnrichedFreePaths.hom (G := G) y z))
    change (μ J _ _ ≫ J.map (EnrichedFreePaths.comp x y z)) ≫ map x z =
      (map x y ⊗ₘ map y z) ≫ E.comp (k x) (k y) (k z)
    apply (cancel_epi (δ J _ _)).1
    rw [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    apply hrc.hom_ext
    rintro ⟨p⟩
    change J.map (EnrichedFreePaths.ι p ▷ _) ≫ J.map (EnrichedFreePaths.comp x y z) ≫ map x z =
      J.map (EnrichedFreePaths.ι p ▷ _) ≫ δ J _ _ ≫ (map x y ⊗ₘ map y z) ≫ E.comp (k x) (k y) (k z)
    rw [← J.map_comp_assoc, EnrichedFreePaths.comp_ι, hwordComp,
      ← δ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, hmap_ι]

private theorem freeLiftExtend_edge {X : Type w} (G : Graph S X) {Y : Type (max w v)}
    {E : EnrichedCategory S' Y} {k : X → Y}
    (a : ∀ e : G.Edge, J.obj (G.label e) ⟶ E.Hom (k (G.src e)) (k (G.tgt e))) (e : G.Edge) :
    J.map ((EnrichedFreePaths.free G).edge e) ≫
      (freeLiftExtend J G a).map (G.src e) (G.tgt e) = a e := by
  have hcol : IsColimit (Cofan.mk (J.obj (EnrichedFreePaths.hom (G := G) (G.src e) (G.tgt e)))
      (fun p : Path G (G.src e) (G.tgt e) ↦ J.map (EnrichedFreePaths.ι p))) :=
    isColimitCofanMkObjOfIsColimit J _ _ (coproductIsCoproduct (word (G := G)))
  change J.map ((ρ_ (G.label e)).inv ≫ EnrichedFreePaths.ι (.cons e (.nil (G.tgt e)))) ≫
    (freeLiftExtend J G a).map (G.src e) (G.tgt e) = a e
  rw [J.map_comp, Category.assoc]
  have hfac : J.map (EnrichedFreePaths.ι (.cons e (.nil (G.tgt e)))) ≫
      (freeLiftExtend J G a).map (G.src e) (G.tgt e) =
      freeLiftWordMap J a (.cons e (.nil (G.tgt e))) := by
    dsimp only [freeLiftExtend]
    exact (isColimitCofanMkObjOfIsColimit J _ _ (coproductIsCoproduct (word (G := G)))).fac
      (Cofan.mk _ fun q ↦ freeLiftWordMap J a q) ⟨.cons e (.nil (G.tgt e))⟩
  rw [hfac]
  change J.map (ρ_ (G.label e)).inv ≫ δ J (G.label e) (𝟙_ S) ≫
    (a e ⊗ₘ (η J ≫ E.id (k (G.tgt e)))) ≫ E.comp _ _ _ = a e
  have hsplit : (a e ⊗ₘ (η J ≫ E.id (k (G.tgt e)))) =
      (J.obj (G.label e) ◁ η J) ≫ (a e ▷ 𝟙_ S') ≫
      (E.Hom (k (G.src e)) (k (G.tgt e)) ◁ E.id (k (G.tgt e))) := by
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [hsplit]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.right_unitality_assoc, ← rightUnitor_inv_naturality_assoc,
    E.comp_id, Category.comp_id]

private theorem freeLiftExtend_unique {X : Type w} (G : Graph S X) {Y : Type (max w v)}
    {E : EnrichedCategory S' Y} {k : X → Y}
    {m n : Over (transportEnr J (EnrichedFreePaths.enrichment (G := G))) E k}
    (h : ∀ e : G.Edge, J.map ((EnrichedFreePaths.free G).edge e) ≫ m.map (G.src e) (G.tgt e) =
      J.map ((EnrichedFreePaths.free G).edge e) ≫ n.map (G.src e) (G.tgt e)) : m = n := by
  cases m with | mk mmap mid mcomp =>
  cases n with | mk nmap nid ncomp =>
  congr
  funext x y
  have hcol : IsColimit (Cofan.mk (J.obj (EnrichedFreePaths.hom (G := G) x y))
      (fun p : Path G x y ↦ J.map (EnrichedFreePaths.ι p))) :=
    isColimitCofanMkObjOfIsColimit J _ _ (coproductIsCoproduct (word (G := G)))
  apply hcol.hom_ext
  rintro ⟨p⟩
  clear hcol
  change J.map (EnrichedFreePaths.ι p) ≫ mmap x y = J.map (EnrichedFreePaths.ι p) ≫ nmap x y
  induction p with
  | nil x =>
    apply (cancel_epi (ε J)).1
    have hm0 := mid x
    have hn0 := nid x
    change (ε J ≫ J.map (EnrichedFreePaths.unit G x)) ≫ mmap x x = E.id (k x) at hm0
    change (ε J ≫ J.map (EnrichedFreePaths.unit G x)) ≫ nmap x x = E.id (k x) at hn0
    rw [Category.assoc] at hm0 hn0
    exact hm0.trans hn0.symm
  | @cons e y p ih =>
    have hcons : EnrichedFreePaths.ι (.cons e p) =
        ((EnrichedFreePaths.free G).edge e ⊗ₘ EnrichedFreePaths.ι p) ≫
          EnrichedFreePaths.comp (G.src e) (G.tgt e) y := by
      have he : (EnrichedFreePaths.free G).edge e =
          (ρ_ (G.label e)).inv ≫ EnrichedFreePaths.ι (.cons e (.nil (G.tgt e))) := rfl
      rw [he, tensorHom_def', Category.assoc, comp_whiskerRight_assoc, EnrichedFreePaths.comp_ι]
      have hw : EnrichedFreePaths.wordComp (G := G) (z := y) (.cons e (.nil (G.tgt e))) =
          (α_ (G.label e) (𝟙_ S) _).hom ≫ G.label e ◁ (λ_ _).hom ≫ EnrichedFreePaths.prepend e y := rfl
      rw [hw]
      have htri : (ρ_ (G.label e)).inv ▷ EnrichedFreePaths.hom (G := G) (G.tgt e) y ≫
          (α_ (G.label e) (𝟙_ S) _).hom ≫ G.label e ◁ (λ_ _).hom = 𝟙 _ := by
        rw [← triangle_assoc_comp_left_inv_assoc, Iso.inv_hom_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
      rw [← Category.assoc ((ρ_ (G.label e)).inv ▷ _), ← Category.assoc _ (G.label e ◁ (λ_ _).hom),
        Category.assoc ((ρ_ (G.label e)).inv ▷ _), htri, Category.id_comp,
        EnrichedFreePaths.prepend_ι]
    apply (cancel_epi (μ J _ _)).1
    rw [hcons, J.map_comp]
    simp only [Category.assoc]
    rw [← μ_natural_assoc, ← μ_natural_assoc]
    have hm' := mcomp (G.src e) (G.tgt e) y
    have hn' := ncomp (G.src e) (G.tgt e) y
    change (μ J _ _ ≫ J.map (EnrichedFreePaths.comp (G.src e) (G.tgt e) y)) ≫ mmap _ _ =
      (mmap _ _ ⊗ₘ mmap _ _) ≫ E.comp _ _ _ at hm'
    change (μ J _ _ ≫ J.map (EnrichedFreePaths.comp (G.src e) (G.tgt e) y)) ≫ nmap _ _ =
      (nmap _ _ ⊗ₘ nmap _ _) ≫ E.comp _ _ _ at hn'
    rw [Category.assoc] at hm' hn'
    erw [hm', hn']
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h e, ih]

/-- Universe-polymorphic composition of `Over` morphisms. -/
private def overComp {X Y : Type w} {Z : Type (max w v)}
    {P : EnrichedCategory S' X} {Q : EnrichedCategory S' Y} {E : EnrichedCategory S' Z}
    {j : X → Y} {k : Y → Z} (a : Over P Q j) (b : Over Q E k) : Over P E (k ∘ j) where
  map x y := a.map x y ≫ b.map (j x) (j y)
  id x := by rw [← Category.assoc, a.id, b.id]; rfl
  comp x y z := by
    rw [← Category.assoc, a.comp, Category.assoc, b.comp, tensorHom_comp_tensorHom_assoc]; rfl

/-- `changeBaseLift J` sends the explicit coequalizer cofork of `EnrichedCocompleteness` to a
colimit cofork in `EnrichedCat S'`, whenever `J` is strong monoidal and preserves `w`-small
colimits. -/
private def changeBaseLift_coforkIsColimit {A B : EnrichedCat.{w, u, w} S} (f g : A ⟶ B) :
    IsColimit ((changeBaseLift.{w, v} J).mapCocone (EnrichedCocompleteness.cofork f g)) := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  let F := EnrichedCocompleteness.freeGenerators f g
  let T := EnrichedCocompleteness.freeRelations f g
  let l := left F
  let r := right F
  let descFn (s : Cocone (parallelPair f g ⋙ changeBaseLift.{w, v} J)) :
      (changeBaseLift.{w, v} J).obj (EnrichedCocompleteness.cofork f g).pt ⟶ s.pt := by
    have hscond : (changeBaseLift.{w, v} J).map f ≫ s.ι.app WalkingParallelPair.one =
        (changeBaseLift.{w, v} J).map g ≫ s.ι.app WalkingParallelPair.one :=
      (s.w WalkingParallelPairHom.left).trans (s.w WalkingParallelPairHom.right).symm
    let objD : Obj f g → s.pt :=
      Quot.lift (fun b ↦ (s.ι.app WalkingParallelPair.one).obj (ULift.up b)) (by
        rintro _ _ ⟨a, rfl, rfl⟩
        exact congrArg (fun h : (changeBaseLift.{w, v} J).obj A ⟶ s.pt ↦ h.obj (ULift.up a))
          hscond)
    let edgeD : ∀ e : (graph f g).Edge,
        J.obj ((graph f g).label e) ⟶ (objD ((graph f g).src e) ⟶[S'] objD ((graph f g).tgt e)) :=
      fun e ↦ (s.ι.app WalkingParallelPair.one).map (ULift.up e.1) (ULift.up e.2)
    let extF := freeLiftExtend J (graph f g) (k := objD) edgeD
    have hrel (e : (relations f g).Edge) :
        J.map (l e) ≫ extF.map ((relations f g).src e) ((relations f g).tgt e) =
        J.map (r e) ≫ extF.map ((relations f g).src e) ((relations f g).tgt e) := by
      have hedge (x y : B) :
          J.map (F.edge (x, y)) ≫ extF.map (objπ f g x) (objπ f g y) =
            (s.ι.app WalkingParallelPair.one).map (ULift.up x) (ULift.up y) :=
        freeLiftExtend_edge J (graph f g) edgeD (x, y)
      cases e with
      | unit x =>
        change J.map (eId S x ≫ F.edge (x, x)) ≫ extF.map (objπ f g x) (objπ f g x) =
          J.map (F.enr.id (objπ f g x)) ≫ extF.map (objπ f g x) (objπ f g x)
        apply (cancel_epi (ε J)).1
        rw [J.map_comp, Category.assoc, hedge]
        have hid := extF.id (objπ f g x)
        change (ε J ≫ J.map (F.enr.id (objπ f g x))) ≫ extF.map (objπ f g x) (objπ f g x) =
          eId S' (objD (objπ f g x)) at hid
        rw [Category.assoc] at hid
        rw [hid, ← Category.assoc]
        exact (s.ι.app WalkingParallelPair.one).map_id (ULift.up x)
      | comp x y z =>
        change J.map (eComp S x y z ≫ F.edge (x, z)) ≫ extF.map (objπ f g x) (objπ f g z) =
          J.map ((F.edge (x, y) ⊗ₘ F.edge (y, z)) ≫ F.enr.comp (objπ f g x) (objπ f g y) (objπ f g z)) ≫
            extF.map (objπ f g x) (objπ f g z)
        apply (cancel_epi (μ J _ _)).1
        rw [J.map_comp, J.map_comp]
        simp only [Category.assoc]
        rw [hedge, ← μ_natural_assoc]
        have hcomp := extF.comp (objπ f g x) (objπ f g y) (objπ f g z)
        change (μ J _ _ ≫ J.map (F.enr.comp (objπ f g x) (objπ f g y) (objπ f g z))) ≫
            extF.map (objπ f g x) (objπ f g z) =
          (extF.map (objπ f g x) (objπ f g y) ⊗ₘ extF.map (objπ f g y) (objπ f g z)) ≫
            eComp S' _ _ _ at hcomp
        rw [Category.assoc] at hcomp
        erw [hcomp]
        rw [tensorHom_comp_tensorHom_assoc, hedge, hedge, ← Category.assoc]
        exact (s.ι.app WalkingParallelPair.one).map_comp (ULift.up x) (ULift.up y) (ULift.up z)
      | identify a b =>
        change J.map (f.map a b ≫ F.edge (f.obj a, f.obj b) ≫
            EnrichedCoequalizers.cast F.enr (obj_condition f g a) (obj_condition f g b)) ≫
            extF.map (objπ f g (g.obj a)) (objπ f g (g.obj b)) =
          J.map (g.map a b ≫ F.edge (g.obj a, g.obj b)) ≫
            extF.map (objπ f g (g.obj a)) (objπ f g (g.obj b))
        rw [J.map_comp, J.map_comp, J.map_comp, Category.assoc, Category.assoc, Category.assoc]
        have hcast : ∀ {u u' v v' : Obj f g} (hu : u = u') (hv : v = v'),
            J.map (EnrichedCoequalizers.cast F.enr hu hv) ≫ extF.map u' v' =
              extF.map u v ≫ eqToHom (congrArg₂ (fun p q : s.pt ↦ p ⟶[S'] q)
                (congrArg objD hu) (congrArg objD hv)) := by
          intro u u' v v' hu hv
          subst u' v'
          simp [EnrichedCoequalizers.cast]
        rw [hcast (obj_condition f g a) (obj_condition f g b)]
        rw [← Category.assoc (J.map (F.edge (f.obj a, f.obj b))), hedge, hedge]
        have homEq := FilteredEnrichedColimits.mapHom_comp hscond
          (a := ULift.up a) (b := ULift.up b) rfl rfl
          (congrArg objD (obj_condition f g a)) (congrArg objD (obj_condition f g b)) rfl rfl
        simp only [FilteredEnrichedColimits.mapHom_rfl] at homEq
        exact homEq
    have hlhs : overComp (transportOver J (lhs F T l)) extF =
        overComp (transportOver J (rhs F T r)) extF := by
      apply freeLiftExtend_unique J ((graph f g).sum (relations f g))
      rintro (e | e)
      · change J.map (T.edge (.inl e)) ≫ J.map ((lhs F T l).map _ _) ≫ extF.map _ _ =
          J.map (T.edge (.inl e)) ≫ J.map ((rhs F T r).map _ _) ≫ extF.map _ _
        rw [← J.map_comp_assoc, ← J.map_comp_assoc]
        erw [T.extend_edge _ (.inl e), T.extend_edge _ (.inl e)]
      · change J.map (T.edge (.inr e)) ≫ J.map ((lhs F T l).map _ _) ≫ extF.map _ _ =
          J.map (T.edge (.inr e)) ≫ J.map ((rhs F T r).map _ _) ≫ extF.map _ _
        rw [← J.map_comp_assoc, ← J.map_comp_assoc]
        erw [T.extend_edge _ (.inr e), T.extend_edge _ (.inr e)]
        exact hrel e
    have hqcol (x y : Obj f g) : IsColimit (Cofork.ofπ
        (J.map (π (lhs F T l) (rhs F T r) x y)) (by
          rw [← J.map_comp, ← J.map_comp, coequalizer.condition]) :
        Cofork (J.map ((lhs F T l).map x y)) (J.map ((rhs F T r).map x y))) :=
      isColimitCoforkMapOfIsColimit J _ (qcol (lhs F T l) (rhs F T r) x y)
    have hpair (x y : Obj f g) :
        J.map ((lhs F T l).map x y) ≫ extF.map x y =
        J.map ((rhs F T r).map x y) ≫ extF.map x y :=
      congrArg (fun u : Over (transportEnr J T.enr) _ objD ↦ u.map x y) hlhs
    let qmap (x y : Obj f g) :
        J.obj ((presented F T l r).Hom x y) ⟶ (objD x ⟶[S'] objD y) :=
      (hqcol x y).desc (Cofork.ofπ (extF.map x y) (hpair x y))
    have hqfac (x y : Obj f g) :
        J.map (π (lhs F T l) (rhs F T r) x y) ≫ qmap x y = extF.map x y :=
      Cofork.IsColimit.π_desc (hqcol x y)
    refine
      { obj := fun x ↦ objD x.down
        map := fun x y ↦ qmap x.down y.down
        map_id := fun x ↦ ?_
        map_comp := fun x y z ↦ ?_ }
    · change (ε J ≫ J.map (F.enr.id x.down ≫ π (lhs F T l) (rhs F T r) x.down x.down)) ≫
        qmap x.down x.down = eId S' (objD x.down)
      rw [J.map_comp, Category.assoc, Category.assoc, hqfac, ← Category.assoc]
      exact extF.id x.down
    · have htcol : IsColimit (Cofork.ofπ
          (J.map (π (lhs F T l) (rhs F T r) x.down y.down ⊗ₘ
            π (lhs F T l) (rhs F T r) y.down z.down)) (by
            rw [← J.map_comp, ← J.map_comp, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
              coequalizer.condition, coequalizer.condition]) :
          Cofork (J.map ((lhs F T l).map x.down y.down ⊗ₘ (lhs F T l).map y.down z.down))
            (J.map ((rhs F T r).map x.down y.down ⊗ₘ (rhs F T r).map y.down z.down))) :=
        isColimitCoforkMapOfIsColimit J _
          (tensorCofork (lhs F T l) (rhs F T r) (sectionMap F T)
            (section_lhs F T l) (section_rhs F T r))
      change (μ J _ _ ≫ J.map (mul (lhs F T l) (rhs F T r) (sectionMap F T)
          (section_lhs F T l) (section_rhs F T r) x.down y.down z.down)) ≫ qmap x.down z.down =
        (qmap x.down y.down ⊗ₘ qmap y.down z.down) ≫ eComp S' _ _ _
      apply (cancel_epi (δ J _ _)).1
      rw [Category.assoc, Functor.Monoidal.δ_μ_assoc]
      apply Cofork.IsColimit.hom_ext htcol
      change J.map (π _ _ x.down y.down ⊗ₘ π _ _ y.down z.down) ≫
        J.map (mul _ _ _ _ _ x.down y.down z.down) ≫ qmap x.down z.down =
        J.map (π _ _ x.down y.down ⊗ₘ π _ _ y.down z.down) ≫
        δ J _ _ ≫ (qmap x.down y.down ⊗ₘ qmap y.down z.down) ≫ eComp S' _ _ _
      rw [← J.map_comp_assoc, π_mul, J.map_comp, Category.assoc, hqfac,
        ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, hqfac, hqfac]
      apply (cancel_epi (μ J _ _)).1
      rw [Functor.Monoidal.μ_δ_assoc, ← Category.assoc]
      exact extF.comp x.down y.down z.down
  have hdesc_π (s : Cocone (parallelPair f g ⋙ changeBaseLift.{w, v} J)) (x y : Obj f g) :
      J.map (π (lhs F T l) (rhs F T r) x y) ≫ (descFn s).map ⟨x⟩ ⟨y⟩ =
        (freeLiftExtend J (graph f g)
          (k := Quot.lift (fun b ↦ (s.ι.app WalkingParallelPair.one).obj (ULift.up b))
            (fun _ _ h ↦ by
              rcases h with ⟨a, rfl, rfl⟩
              exact congrArg (fun h : (changeBaseLift.{w, v} J).obj A ⟶ s.pt ↦ h.obj (ULift.up a))
                ((s.w WalkingParallelPairHom.left).trans (s.w WalkingParallelPairHom.right).symm)))
          (fun e ↦ (s.ι.app WalkingParallelPair.one).map (ULift.up e.1) (ULift.up e.2))).map x y :=
    Cofork.IsColimit.π_desc (isColimitCoforkMapOfIsColimit J _ (qcol (lhs F T l) (rhs F T r) x y))
  refine
    { desc := descFn
      fac := fun s j ↦ ?_
      uniq := fun s m hm ↦ ?_ }
  · have h1 : (changeBaseLift.{w, v} J).map (resultLeg F T) ≫ descFn s =
        s.ι.app WalkingParallelPair.one := by
      refine EnrichedFunctor.ext S' (fun _ ↦ rfl) (fun x y ↦ ?_)
      change (J.map (F.edge (x.down, y.down) ≫ π (lhs F T l) (rhs F T r) _ _) ≫
        (descFn s).map ⟨objπ f g x.down⟩ ⟨objπ f g y.down⟩) ≫ 𝟙 _ = _
      rw [Category.comp_id, J.map_comp, Category.assoc]
      erw [hdesc_π s (objπ f g x.down) (objπ f g y.down)]
      exact freeLiftExtend_edge J (graph f g) _ (x.down, y.down)
    cases j with
    | one => exact h1
    | zero =>
      change (changeBaseLift.{w, v} J).map (f ≫ resultLeg F T) ≫ descFn s =
        s.ι.app WalkingParallelPair.zero
      rw [Functor.map_comp, Category.assoc, h1]
      exact s.w WalkingParallelPairHom.left
  · have hscond : (changeBaseLift.{w, v} J).map f ≫ s.ι.app WalkingParallelPair.one =
        (changeBaseLift.{w, v} J).map g ≫ s.ι.app WalkingParallelPair.one :=
      (s.w WalkingParallelPairHom.left).trans (s.w WalkingParallelPairHom.right).symm
    let objD : Obj f g → s.pt :=
      Quot.lift (fun b ↦ (s.ι.app WalkingParallelPair.one).obj (ULift.up b)) (by
        rintro _ _ ⟨a, rfl, rfl⟩
        exact congrArg (fun h : (changeBaseLift.{w, v} J).obj A ⟶ s.pt ↦ h.obj (ULift.up a))
          hscond)
    have hm1 : (changeBaseLift.{w, v} J).map (resultLeg F T) ≫ m =
        s.ι.app WalkingParallelPair.one := hm WalkingParallelPair.one
    have ho : ∀ x : ULift.{v, w} (Obj f g), m.obj x = objD x.down := by
      rintro ⟨x⟩
      refine Quot.inductionOn x fun b ↦ ?_
      exact congrArg (fun h : (changeBaseLift.{w, v} J).obj B ⟶ s.pt ↦ h.obj (ULift.up b)) hm1
    refine EnrichedFunctor.ext S' ho (fun x y ↦ ?_)
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    have hqcol (a b : Obj f g) : IsColimit (Cofork.ofπ
        (J.map (π (lhs F T l) (rhs F T r) a b)) (by
          rw [← J.map_comp, ← J.map_comp, coequalizer.condition]) :
        Cofork (J.map ((lhs F T l).map a b)) (J.map ((rhs F T r).map a b))) :=
      isColimitCoforkMapOfIsColimit J _ (qcol (lhs F T l) (rhs F T r) a b)
    let mOver : Over (transportEnr J F.enr) (inferInstance : EnrichedCategory S' s.pt) objD :=
      { map := fun a b ↦ J.map (π (lhs F T l) (rhs F T r) a b) ≫
          FilteredEnrichedColimits.mapHom m (ho ⟨a⟩) (ho ⟨b⟩)
        id := fun a ↦ by
          change (ε J ≫ J.map (F.enr.id a)) ≫ J.map (π _ _ a a) ≫ _ = eId S' (objD a)
          rw [Category.assoc, ← J.map_comp_assoc, ← Category.assoc]
          exact FilteredEnrichedColimits.mapHom_id m (ho ⟨a⟩)
        comp := fun a b c ↦ by
          change (μ J _ _ ≫ J.map (F.enr.comp a b c)) ≫ J.map (π _ _ a c) ≫ _ =
            ((J.map (π _ _ a b) ≫ _) ⊗ₘ (J.map (π _ _ b c) ≫ _)) ≫ eComp S' _ _ _
          rw [Category.assoc, ← J.map_comp_assoc,
            ← π_mul (lhs F T l) (rhs F T r) (sectionMap F T) (section_lhs F T l) (section_rhs F T r),
            J.map_comp, Category.assoc, ← μ_natural_assoc, ← tensorHom_comp_tensorHom_assoc]
          congr 1
          rw [← Category.assoc]
          exact FilteredEnrichedColimits.mapHom_eComp m (ho ⟨a⟩) (ho ⟨b⟩) (ho ⟨c⟩) }
    have hmOver : mOver = freeLiftExtend J (graph f g) (k := objD)
        (fun e ↦ (s.ι.app WalkingParallelPair.one).map (ULift.up e.1) (ULift.up e.2)) := by
      apply freeLiftExtend_unique J (graph f g)
      rintro ⟨a, b⟩
      rw [freeLiftExtend_edge]
      change J.map (F.edge (a, b)) ≫ J.map (π _ _ _ _) ≫
        FilteredEnrichedColimits.mapHom m (ho ⟨objπ f g a⟩) (ho ⟨objπ f g b⟩) =
        (s.ι.app WalkingParallelPair.one).map (ULift.up a) (ULift.up b)
      rw [← J.map_comp_assoc]
      have hh := FilteredEnrichedColimits.mapHom_comp hm1 (a := ULift.up a) (b := ULift.up b)
        rfl rfl (ho ⟨objπ f g a⟩) (ho ⟨objπ f g b⟩) rfl rfl
      simp only [FilteredEnrichedColimits.mapHom_rfl] at hh
      exact hh
    apply Cofork.IsColimit.hom_ext (hqcol x y)
    change J.map (π _ _ x y) ≫ FilteredEnrichedColimits.mapHom m (ho ⟨x⟩) (ho ⟨y⟩) =
      J.map (π _ _ x y) ≫ (descFn s).map ⟨x⟩ ⟨y⟩
    rw [hdesc_π s x y]
    exact congrArg (fun u : Over (transportEnr J F.enr) _ objD ↦ u.map x y) hmOver

/-- `changeBaseLift J` preserves coequalizers whenever `J` is strong monoidal and preserves
`w`-small colimits. -/
theorem preservesCoequalizers_changeBaseLift :
    PreservesColimitsOfShape WalkingParallelPair (changeBaseLift.{w, v} J) := by
  constructor
  intro F
  let e : parallelPair (F.map WalkingParallelPairHom.left) (F.map WalkingParallelPairHom.right) ≅ F :=
    (diagramIsoParallelPair F).symm
  suffices PreservesColimit
      (parallelPair (F.map WalkingParallelPairHom.left) (F.map WalkingParallelPairHom.right))
      (changeBaseLift.{w, v} J) from
    preservesColimit_of_iso_diagram (changeBaseLift.{w, v} J) e
  exact preservesColimit_of_preserves_colimit_cocone
    (EnrichedCocompleteness.coforkIsColimit _ _)
    (changeBaseLift_coforkIsColimit J _ _)

/-- A strong monoidal functor `J : S ⥤ S'` preserving `w`-small colimits induces a universe-lifting
base-change functor `changeBaseLift J : EnrichedCat S ⥤ EnrichedCat S'` that preserves all
`w`-small colimits. -/
theorem preservesColimitsOfSize_changeBaseLift
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)] :
    PreservesColimitsOfSize.{w, w} (changeBaseLift.{w, v} J) := by
  have : HasCoproducts.{w} (EnrichedCat.{w, u, w} S) := EnrichedCoproducts.hasCoproducts
  have : HasCoequalizers (EnrichedCat.{w, u, w} S) := EnrichedCocompleteness.hasCoequalizers
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have : ∀ I : Type w, PreservesColimitsOfShape (Discrete I) (changeBaseLift.{w, v} J) :=
    preservesCoproducts_changeBaseLift J
  have : PreservesColimitsOfShape WalkingParallelPair (changeBaseLift.{w, v} J) :=
    preservesCoequalizers_changeBaseLift J
  exact preservesColimits_of_preservesCoequalizers_and_coproducts (changeBaseLift.{w, v} J)

end Coequalizers

/-! ### Compatibility with walking arrows and enriched localization -/

section Localization

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  [HasInitial S] [HasInitial S']
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  (J : S ⥤ S') [J.Monoidal] [PreservesColimit (Functor.empty.{0} S) J]

/-- For a strong monoidal `J : S ⥤ S'` preserving the initial object, the walking arrow `[1]_{S'}`
is canonically isomorphic to `(changeBaseLift J).obj [1]_S`. -/
def walkingArrowUnitIso :
    walkingArrow (𝟙_ S') ≅ (changeBaseLift.{w, v} J).obj (walkingArrow (𝟙_ S)) := by
  let hom : walkingArrow (𝟙_ S') ⟶ (changeBaseLift.{w, v} J).obj (walkingArrow (𝟙_ S)) :=
    WalkingArrow.desc (𝟙_ S') (ULift.up (WalkingArrow.Obj.source : walkingArrow (𝟙_ S)))
      (ULift.up (WalkingArrow.Obj.target : walkingArrow (𝟙_ S))) (ε J)
  have hinit : IsInitial (J.obj (⊥_ S)) := initialIsInitial.isInitialObj J _
  let objInv : ULift.{v, w} (walkingArrow (𝟙_ S)) → walkingArrow (𝟙_ S')
    | ⟨.source⟩ => .source
    | ⟨.target⟩ => .target
  let inv : (changeBaseLift.{w, v} J).obj (walkingArrow (𝟙_ S)) ⟶ walkingArrow (𝟙_ S') :=
    { obj := objInv
      map := fun x y ↦
        match x, y with
        | ⟨.source⟩, ⟨.source⟩ => η J
        | ⟨.target⟩, ⟨.target⟩ => η J
        | ⟨.source⟩, ⟨.target⟩ => η J
        | ⟨.target⟩, ⟨.source⟩ => hinit.to _
      map_id := fun x ↦ by
        rcases x with ⟨x⟩
        cases x <;>
        · change (ε J ≫ J.map (𝟙 (𝟙_ S))) ≫ η J = 𝟙 (𝟙_ S')
          rw [J.map_id, Category.comp_id, Functor.Monoidal.ε_η]
      map_comp := fun x y z ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
        have hleft : (μ J (𝟙_ S) (𝟙_ S) ≫ J.map (λ_ (𝟙_ S)).hom) ≫ η J =
            (η J ⊗ₘ η J) ≫ (λ_ (𝟙_ S')).hom := by
          apply (cancel_epi (ε J ⊗ₘ ε J)).1
          rw [tensorHom_comp_tensorHom_assoc, Functor.Monoidal.ε_η,
            id_tensorHom_id, Category.id_comp, tensorHom_def', Category.assoc, Category.assoc,
            ← Functor.LaxMonoidal.left_unitality_assoc,
            leftUnitor_naturality_assoc, Functor.Monoidal.ε_η, Category.comp_id]
        cases x <;> cases y <;> cases z
        · exact hleft
        · exact hleft
        · exact (hinit.isInitialObj (tensorLeft _) _).hom_ext _ _
        · change (μ J (𝟙_ S) (𝟙_ S) ≫ J.map (ρ_ (𝟙_ S)).hom) ≫ η J =
            (η J ⊗ₘ η J) ≫ (ρ_ (𝟙_ S')).hom
          simpa only [unitors_equal] using hleft
        · exact (hinit.isInitialObj (tensorRight _) _).hom_ext _ _
        · exact (hinit.isInitialObj (tensorRight _) _).hom_ext _ _
        · exact (hinit.isInitialObj (tensorLeft _) _).hom_ext _ _
        · exact hleft }
  refine
    { hom := hom
      inv := inv
      hom_inv_id := WalkingArrow.ext (𝟙_ S') rfl rfl (by
        change (ε J ≫ η J) ≫ 𝟙 _ = 𝟙 (𝟙_ S')
        rw [Category.comp_id, Functor.Monoidal.ε_η])
      inv_hom_id := EnrichedFunctor.ext S' (fun ⟨x⟩ ↦ by cases x <;> rfl) (fun ⟨x⟩ ⟨y⟩ ↦ by
        cases x <;> cases y
        · change (η J ≫ (ε J ≫ J.map (𝟙 (𝟙_ S)))) ≫ 𝟙 _ = 𝟙 _
          rw [J.map_id, Category.comp_id, Category.comp_id, Functor.Monoidal.η_ε]
        · change (η J ≫ ε J) ≫ 𝟙 _ = 𝟙 _
          rw [Category.comp_id, Functor.Monoidal.η_ε]
        · exact hinit.hom_ext _ _
        · change (η J ≫ (ε J ≫ J.map (𝟙 (𝟙_ S)))) ≫ 𝟙 _ = 𝟙 _
          rw [J.map_id, Category.comp_id, Category.comp_id, Functor.Monoidal.η_ε]) }

/-- Lift a localization interval `i : [1]_S ⟶ E` along `changeBaseLift J`. -/
def liftLocalizationInterval {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) :
    walkingArrow (𝟙_ S') ⟶ (changeBaseLift.{w, v} J).obj E :=
  (walkingArrowUnitIso J).hom ≫ (changeBaseLift.{w, v} J).map i

/-- Lift a localization family `ψ : W → ([1]_S ⟶ C)` along `changeBaseLift J`. -/
def liftLocalizationFamily {C : EnrichedCat.{w, u, w} S} {W : Type w}
    (ψ : W → (walkingArrow (𝟙_ S) ⟶ C)) :
    ULift.{v, w} W → (walkingArrow (𝟙_ S') ⟶ (changeBaseLift.{w, v} J).obj C) :=
  fun w ↦ (walkingArrowUnitIso J).hom ≫ (changeBaseLift.{w, v} J).map (ψ w.down)

/-- `changeBaseLift J` commutes canonically with the enriched localization of HTT Notation A.3.5.1
whenever `J` is strong monoidal and preserves `w`-small colimits. -/
def changeBaseLift_enrichedLocalizationIso
    [HasColimitsOfSize.{w, w} S]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
    [PreservesColimitsOfSize.{w, w} J]
    [HasPushouts (EnrichedCat.{w, u, w} S)]
    [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    {E C : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ S) ⟶ C)) :
    (changeBaseLift.{w, v} J).obj (enrichedLocalization i ψ) ≅
      enrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ) := by
  have : PreservesColimitsOfSize.{w, w} (changeBaseLift.{w, v} J) :=
    preservesColimitsOfSize_changeBaseLift J
  have : PreservesColimitsOfSize.{0, 0} (changeBaseLift.{w, v} J) :=
    preservesSmallestColimits_of_preservesColimits (changeBaseLift.{w, v} J)
  have hpo : IsPushout
      ((changeBaseLift.{w, v} J).map (Limits.Sigma.map fun _ : W ↦ i))
      ((changeBaseLift.{w, v} J).map (Limits.Sigma.desc ψ))
      ((changeBaseLift.{w, v} J).map (Limits.Sigma.desc (enrichedLocalizationCell i ψ)))
      ((changeBaseLift.{w, v} J).map (toEnrichedLocalization i ψ)) :=
    (isPushout_enrichedLocalization i ψ).map (changeBaseLift.{w, v} J)
  have hcop₁ : IsColimit (Cofan.mk ((changeBaseLift.{w, v} J).obj (∐ fun _ : W ↦ walkingArrow (𝟙_ S)))
      fun w ↦ (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ walkingArrow (𝟙_ S)) w)) :=
    isColimitCofanMkObjOfIsColimit (changeBaseLift.{w, v} J) _ _ (coproductIsCoproduct _)
  have hcop₂ : IsColimit (Cofan.mk ((changeBaseLift.{w, v} J).obj (∐ fun _ : W ↦ E))
      fun w ↦ (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ E) w)) :=
    isColimitCofanMkObjOfIsColimit (changeBaseLift.{w, v} J) _ _ (coproductIsCoproduct _)
  let cE : Cofan (fun _ : W ↦ (changeBaseLift.{w, v} J).obj E) :=
    Cofan.mk (enrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ))
      fun w ↦ enrichedLocalizationCell (liftLocalizationInterval J i)
        (liftLocalizationFamily J ψ) (ULift.up w)
  have hfac2 (w : W) : (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ E) w) ≫
      hcop₂.desc cE =
      enrichedLocalizationCell (liftLocalizationInterval J i)
        (liftLocalizationFamily J ψ) (ULift.up w) :=
    hcop₂.fac cE ⟨w⟩
  let hom : (changeBaseLift.{w, v} J).obj (enrichedLocalization i ψ) ⟶
      enrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ) :=
    hpo.desc (hcop₂.desc cE)
      (toEnrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ))
      (hcop₁.hom_ext fun ⟨w⟩ ↦ by
        change (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ walkingArrow (𝟙_ S)) w) ≫
            (changeBaseLift.{w, v} J).map (Limits.Sigma.map fun _ : W ↦ i) ≫
            hcop₂.desc cE =
          (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ walkingArrow (𝟙_ S)) w) ≫
            (changeBaseLift.{w, v} J).map (Limits.Sigma.desc ψ) ≫
            toEnrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ)
        rw [← Functor.map_comp_assoc, Limits.Sigma.ι_map, Functor.map_comp_assoc, hfac2 w]
        rw [← Functor.map_comp_assoc, Limits.Sigma.ι_comp_desc]
        have hc := enrichedLocalizationCell_condition (liftLocalizationInterval J i)
          (liftLocalizationFamily J ψ) (ULift.up w)
        dsimp only [liftLocalizationInterval, liftLocalizationFamily] at hc
        rw [Category.assoc, Category.assoc] at hc
        exact (cancel_epi (walkingArrowUnitIso J).hom).1 hc)
  let inv : enrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ) ⟶
      (changeBaseLift.{w, v} J).obj (enrichedLocalization i ψ) :=
    enrichedLocalizationDesc
      ((changeBaseLift.{w, v} J).map (toEnrichedLocalization i ψ))
      (fun w ↦ (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i ψ w.down))
      (fun w ↦ by
        dsimp only [liftLocalizationInterval, liftLocalizationFamily]
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          enrichedLocalizationCell_condition])
  refine
    { hom := hom
      inv := inv
      hom_inv_id := hpo.hom_ext
        (hcop₂.hom_ext fun ⟨w⟩ ↦ by
          change (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ E) w) ≫
              (changeBaseLift.{w, v} J).map (Limits.Sigma.desc (enrichedLocalizationCell i ψ)) ≫
              hom ≫ inv =
            (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ E) w) ≫
              (changeBaseLift.{w, v} J).map (Limits.Sigma.desc (enrichedLocalizationCell i ψ)) ≫
              𝟙 _
          rw [Category.comp_id]
          have h1 : (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ E) w) ≫
              (changeBaseLift.{w, v} J).map (Limits.Sigma.desc (enrichedLocalizationCell i ψ)) ≫
              hom =
              enrichedLocalizationCell (liftLocalizationInterval J i)
                (liftLocalizationFamily J ψ) (ULift.up w) := by
            dsimp only [hom]
            rw [hpo.inl_desc, hfac2 w]
          rw [← Category.assoc _ hom inv, ← Category.assoc _ _ inv, h1]
          dsimp only [inv]
          rw [enrichedLocalizationCell_desc, ← Functor.map_comp, Limits.Sigma.ι_comp_desc])
        (by
          dsimp only [hom, inv]
          rw [Category.comp_id, hpo.inr_desc_assoc, toEnrichedLocalization_desc])
      inv_hom_id := enrichedLocalization_hom_ext
        (by
          dsimp only [hom, inv]
          rw [Category.comp_id, toEnrichedLocalization_desc_assoc, hpo.inr_desc])
        (fun w ↦ by
          dsimp only [hom, inv]
          rw [Category.comp_id, enrichedLocalizationCell_desc_assoc]
          have h1 : (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i ψ w.down) =
              (changeBaseLift.{w, v} J).map (Limits.Sigma.ι (fun _ : W ↦ E) w.down) ≫
                (changeBaseLift.{w, v} J).map (Limits.Sigma.desc (enrichedLocalizationCell i ψ)) := by
            rw [← Functor.map_comp, Limits.Sigma.ι_comp_desc]
          rw [h1, Category.assoc, hpo.inl_desc, hfac2 w.down]) }

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_hom
    [HasColimitsOfSize.{w, w} S]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
    [PreservesColimitsOfSize.{w, w} J]
    [HasPushouts (EnrichedCat.{w, u, w} S)]
    [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    {E C : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ S) ⟶ C)) :
    (changeBaseLift.{w, v} J).map (toEnrichedLocalization i ψ) ≫
        (changeBaseLift_enrichedLocalizationIso J i ψ).hom =
      toEnrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ) := by
  dsimp only [changeBaseLift_enrichedLocalizationIso]
  exact IsPushout.inr_desc _ _ _ _

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_inv
    [HasColimitsOfSize.{w, w} S]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
    [PreservesColimitsOfSize.{w, w} J]
    [HasPushouts (EnrichedCat.{w, u, w} S)]
    [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    {E C : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ S) ⟶ C)) :
    toEnrichedLocalization (liftLocalizationInterval J i) (liftLocalizationFamily J ψ) ≫
        (changeBaseLift_enrichedLocalizationIso J i ψ).inv =
      (changeBaseLift.{w, v} J).map (toEnrichedLocalization i ψ) := by
  dsimp only [changeBaseLift_enrichedLocalizationIso]
  exact toEnrichedLocalization_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv
    [HasColimitsOfSize.{w, w} S]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
    [∀ Z : S, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
    [PreservesColimitsOfSize.{w, w} J]
    [HasPushouts (EnrichedCat.{w, u, w} S)]
    [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    {E C : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ S) ⟶ C)) (w : ULift.{v, w} W) :
    enrichedLocalizationCell (liftLocalizationInterval J i) (liftLocalizationFamily J ψ) w ≫
        (changeBaseLift_enrichedLocalizationIso J i ψ).inv =
      (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i ψ w.down) := by
  dsimp only [changeBaseLift_enrichedLocalizationIso]
  exact enrichedLocalizationCell_desc _ _ _ _

end Localization

end

end HigherToposTheory.EnrichedModel
