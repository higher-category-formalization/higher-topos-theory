module

public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
public import HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open SimplicialPresheafDiagram

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
variable [∀ x y : B, IsIso (i.map x y)]

set_option backward.isDefEq.respectTransparency false

private abbrev unmapH {x y : B} {n : SimplexCategoryᵒᵖ}
    (h : H (i.obj x) (i.obj y) n) : H x y n :=
  (inv (i.map x y)).app n h

private theorem mapH_unmapH {x y : B} {n : SimplexCategoryᵒᵖ}
    (h : H (i.obj x) (i.obj y) n) : mapH i (unmapH i h) = h :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (i.map x y)) n) h

private theorem unmapH_mapH {x y : B} {n : SimplexCategoryᵒᵖ}
    (h : H x y n) : unmapH i (mapH i h) = h :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (i.map x y)) n) h

private theorem unmapH_id (x : B) (n : SimplexCategoryᵒᵖ) :
    unmapH i (lid (i.obj x) n) = lid x n := by
  rw [← mapH_id, unmapH_mapH]

private theorem unmapH_comp_mapH {x y z : B} {n : SimplexCategoryᵒᵖ}
    (h : H (i.obj x) (i.obj y) n) (k : H y z n) :
    unmapH i (comp h (mapH i k)) = comp (unmapH i h) k := by
  apply ((ConcreteCategory.bijective_of_isIso ((i.map x z).app n)).1)
  change mapH i (unmapH i (comp h (mapH i k))) = mapH i (comp (unmapH i h) k)
  rw [mapH_unmapH, mapH_comp, mapH_unmapH]

private def unitInverseValue (F : SimplicialPresheaf B) (x : B)
    (n : SimplexCategoryᵒᵖ) : Coend i F (i.obj x) n → (F.value x).obj n :=
  Quot.lift (fun z ↦ act F (unmapH i z.2.1) z.2.2) (by
    intro a b h
    cases h with
    | step p f v =>
      change act F (unmapH i p) (act F f v) = act F (unmapH i (comp p (mapH i f))) v
      rw [unmapH_comp_mapH, act_comp])

private def unitInverse (F : SimplicialPresheaf B) (x : B) :
    coendValue i F (i.obj x) ⟶ F.value x where
  app n := ↾(unitInverseValue i F x n)
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨y, h, v⟩
    change act F (unmapH i ((i.obj x ⟶[SSet.{u}] i.obj y).map a h)) ((F.value y).map a v) =
      (F.value x).map a (act F (unmapH i h) v)
    rw [act_map]
    exact congrArg (fun f ↦ act F f ((F.value y).map a v))
      ((inv (i.map x y)).naturality_apply a h)

private theorem unitValue_comp_unitInverse (F : SimplicialPresheaf B) (x : B) :
    unitValue i F x ≫ unitInverse i F x = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  change act F (unmapH i (lid (i.obj x) n)) v = v
  rw [unmapH_id, act_id]

private theorem unitInverse_comp_unitValue (F : SimplicialPresheaf B) (x : B) :
    unitInverse i F x ≫ unitValue i F x = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨y, h, v⟩
  change Quot.mk (Balance i F (i.obj x) n) ⟨x, lid (i.obj x) n, act F (unmapH i h) v⟩ =
    Quot.mk _ ⟨y, h, v⟩
  have hbal := Quot.sound (Balance.step (i := i) (F := F) (lid (i.obj x) n) (unmapH i h) v)
  change _ = Quot.mk (Balance i F (i.obj x) n)
    ⟨y, comp (lid (i.obj x) n) (mapH i (unmapH i h)), v⟩ at hbal
  rw [comp_lid, mapH_unmapH] at hbal
  exact hbal

omit [∀ x y : B, IsIso (i.map x y)] in
private theorem extendUnitComponent_eq_unitValue (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    extendUnitComponent i F x = unitValue i F.diagram.presheaf x := by
  let L := SimplicialPresheafDiagram.extend i
  let R := SimplicialPresheafDiagram.restrict i
  let unit : F.diagram ⟶ R.obj (L.obj F.diagram) :=
    SimplicialPresheafDiagram.extensionUnit i F.diagram
  have h : unit ≫ R.map (𝟙 (L.obj F.diagram)) = unit :=
    (congrArg (unit ≫ ·) (R.map_id _)).trans (Category.comp_id _)
  exact (congrArg (fun a ↦ SimplicialPresheafDiagram.component a x) h).trans
    (extensionUnit_component i F.diagram x)

private theorem yoneda_translate {C : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf C)
    {x y : C} (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
    (a : (Δ[1] : SSet.{u}) ⟶ F.value y) :
    SSet.yonedaEquiv (F.translateSimplex g a) =
      act F (SSet.yonedaEquiv g) (SSet.yonedaEquiv a) := by
  rw [SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
  rfl

private theorem yoneda_const_edge {Z : SSet.{u}} (s : Z _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const s : (Δ[1] : SSet.{u}) ⟶ Z) = Z.σ 0 s := by
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]

private theorem unitInverse_translate_generator (F : MarkedSimplicialPresheafDiagram B)
    (x : B) (d : D)
    (g : (Δ[1] : SSet.{u}) ⟶ (i.obj x ⟶[SSet.{u}] d))
    (a : (Δ[1] : SSet.{u}) ⟶ (extensionDiagram i F).presheaf.value d)
    (y : B) (h : H d (i.obj y) (Opposite.op ⦋1⦌))
    (v : (F.diagram.presheaf.value y) _⦋1⦌)
    (ha : SSet.yonedaEquiv a = Quot.mk (Balance i F.diagram.presheaf d _) ⟨y, h, v⟩) :
    (extensionDiagram i F).presheaf.translateSimplex g a ≫ unitInverse i F.diagram.presheaf x =
      F.diagram.presheaf.translateSimplex
        (SSet.yonedaEquiv.symm (unmapH i (comp (SSet.yonedaEquiv g) h)))
        (SSet.yonedaEquiv.symm v) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yoneda_translate, yoneda_translate, ha, extend_act,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private theorem unitInverse_mem (F : MarkedSimplicialPresheafDiagram B) (x : B)
    {e : (Δ[1] : SSet.{u}) ⟶ (extensionObj i F).diagram.presheaf.value (i.obj x)}
    (he : e ∈ (extensionObj i F).marked (i.obj x)) :
    e ≫ unitInverse i F.diagram.presheaf x ∈ F.marked x := by
  rcases he with ⟨d, g, a, ha, rfl⟩
  rcases ha with ⟨v, rfl⟩ | ⟨y, hy, b, hb, rfl⟩
  · change Coend i F.diagram.presheaf d (Opposite.op ⦋0⦌) at v
    refine Quot.inductionOn v ?_
    rintro ⟨y, k, w⟩
    let v' := Quot.mk (Balance i F.diagram.presheaf d (Opposite.op ⦋0⦌)) ⟨y, k, w⟩
    have h : SSet.yonedaEquiv (SSet.const v' :
        (Δ[1] : SSet.{u}) ⟶ (extensionDiagram i F).presheaf.value d) =
        Quot.mk (Balance i F.diagram.presheaf d _) ⟨y,
          (d ⟶[SSet.{u}] i.obj y).σ 0 k, (F.diagram.presheaf.value y).σ 0 w⟩ := by
      rw [yoneda_const_edge]
      rfl
    rw [unitInverse_translate_generator i F x d g _ y _ _ h]
    apply F.action_mem
    rw [← yoneda_const_edge, Equiv.symm_apply_apply]
    exact F.const_mem y w
  · subst d
    rw [eqToHom_refl, Category.comp_id, extendUnitComponent_eq_unitValue]
    have h : SSet.yonedaEquiv (b ≫ unitValue i F.diagram.presheaf y) =
        Quot.mk (Balance i F.diagram.presheaf (i.obj y) _) ⟨y, lid (i.obj y) _, SSet.yonedaEquiv b⟩ := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [unitInverse_translate_generator i F x (i.obj y) g _ y _ _ h, Equiv.symm_apply_apply]
    exact F.action_mem _ hb

/-- At an original indexing object, a Homwise isomorphism induces an isomorphism
on the actual marked enriched extension unit. -/
def extendUnitValueIso (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    F.value x ≅ ((extend i).obj F).value (i.obj x) where
  hom := ⟨extendUnitComponent i F x, fun {_} h ↦ extendUnitComponent_mem i F x h⟩
  inv := ⟨unitInverse i F.diagram.presheaf x, unitInverse_mem i F x⟩
  hom_inv_id := MarkedSSet.hom_ext (by
    change extendUnitComponent i F x ≫ unitInverse i F.diagram.presheaf x = 𝟙 _
    rw [extendUnitComponent_eq_unitValue, unitValue_comp_unitInverse])
  inv_hom_id := MarkedSSet.hom_ext (by
    change unitInverse i F.diagram.presheaf x ≫ extendUnitComponent i F x = 𝟙 _
    rw [extendUnitComponent_eq_unitValue, unitInverse_comp_unitValue])


/-- Evaluation at an original object commutes with marked enriched extension
along a Homwise isomorphism. The forward comparison uses the extension unit. -/
def extendUnitValueNatIso (x : B) :
    evaluate x ≅ extend i ⋙ evaluate (i.obj x) :=
  NatIso.ofComponents (fun F ↦ extendUnitValueIso i F x) (fun {F G} a ↦ by
    apply MarkedSSet.hom_ext
    have h := congrArg (fun k ↦ SimplicialPresheafDiagram.component k x)
      ((SimplicialPresheafDiagram.extendAdjunction i).unit.naturality a.hom)
    change SimplicialPresheafDiagram.component
      (a.hom ≫ (SimplicialPresheafDiagram.extendAdjunction i).unit.app G.diagram) x =
      SimplicialPresheafDiagram.component
        ((SimplicialPresheafDiagram.extendAdjunction i).unit.app F.diagram ≫
          (SimplicialPresheafDiagram.restrict i).map
            ((SimplicialPresheafDiagram.extend i).map a.hom)) x at h
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.restrict_component] at h
    exact h)


omit [∀ x y : B, IsIso (i.map x y)] in
/-- The marked restriction evaluates at the image of the original label. -/
def restrictionValueNatIso (x : B) :
    restrict i ⋙ evaluate x ≅ evaluate (i.obj x) :=
  NatIso.ofComponents (fun F ↦ Iso.refl (F.value (i.obj x))) (fun {F G} f ↦ by
    change component ((restrict i).map f) x ≫ 𝟙 _ = 𝟙 _ ≫ component f (i.obj x)
    rw [Category.comp_id, Category.id_comp]
    apply MarkedSSet.hom_ext
    exact SimplicialPresheafDiagram.restrict_component i f.hom x)

/-- The transpose formula after evaluating the marked extension adjunction. -/
theorem extendAdjunction_homEquiv_evaluate (F : MarkedSimplicialPresheafDiagram B)
    (G : MarkedSimplicialPresheafDiagram D) (a : (extend i).obj F ⟶ G) (x : B) :
    (evaluate x).map ((extendAdjunction i).homEquiv F G a) ≫
      (restrictionValueNatIso i x).hom.app G =
    (extendUnitValueNatIso i x).hom.app F ≫ (evaluate (i.obj x)).map a := by
  apply MarkedSSet.hom_ext
  unfold MarkedSimplicialPresheafDiagram.extendAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  unfold restrictionValueNatIso extendUnitValueNatIso
  change SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv F.diagram G.diagram a.hom) x ≫
      𝟙 (G.diagram.presheaf.value (i.obj x)) =
    extendUnitComponent i F x ≫ SimplicialPresheafDiagram.component a.hom (i.obj x)
  exact (Category.comp_id _).trans (homEquiv_component i F G a.hom x)


end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
