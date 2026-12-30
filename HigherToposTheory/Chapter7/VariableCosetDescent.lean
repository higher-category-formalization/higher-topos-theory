module

public import HigherToposTheory.Chapter7.CosetDescent
-- At the pinned mathlib version, the type of `functorFrom` uses nonexported equality proofs.
import all Mathlib.CategoryTheory.Grothendieck

/-! # Residual descent for sections with varying coefficients over BG

[HTT Remark 7.1.6.14 (IAS April 2017, p. 716)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
compares homotopy fixed points at successive levels. For its discrete groupoid model,
this module allows a coefficient category with a projection to BG, not just
constant coefficients. Sections have the original G-label on every arrow;
morphisms between them must be vertical. We construct the comparison with the total
coset groupoid and extract and reassemble the quotient transport, with both coherence
laws, without choosing a splitting. This is an ordinary category of strict lifts;
for an isofibration of groupoids it is the usual strict section model. We are not
identifying general spaces over the profinite site or proving the full ∞-topos remark.
-/

@[expose] public section

open CategoryTheory
universe u v w z e
namespace HigherToposTheory.VariableCosetDescent
open CosetDescent
variable {G Q : Type u} [Group G] [Group Q]
variable {C : Type v} [Category.{w} C] {E : Type z} [Category.{e} E]

/-- Strict lifts into a coefficient category *over* BG. Not the full functor category:
every lifting arrow has the prescribed original base label. -/
abbrev Lifts (t : C ⥤ SingleObj G) (p : E ⥤ SingleObj G) :=
  { F : C ⥤ E // ∀ {x y : C} (f : x ⟶ y), p.map (F.map f) = t.map f }

variable {t : C ⥤ SingleObj G} {p : E ⥤ SingleObj G}
instance : Category (Lifts t p) where
  Hom F K := {η : F.val ⟶ K.val // ∀ x, p.map (η.app x) = 1}
  id F := ⟨𝟙 F.val,fun x => p.map_id _⟩
  comp f g := ⟨f.val ≫ g.val,fun x => by
    change p.map (f.val.app x ≫ g.val.app x) = 1
    rw [p.map_comp,f.2 x,g.2 x]
    change (1:G)*1 = 1
    simp⟩
  id_comp f := by apply Subtype.ext; exact Category.id_comp _
  comp_id f := by apply Subtype.ext; exact Category.comp_id _
  assoc f g h := by apply Subtype.ext; exact Category.assoc _ _ _

theorem vertical_ext {F K : Lifts t p} {f g : F ⟶ K} (h : ∀ x, f.val.app x = g.val.app x) : f = g :=
  Subtype.ext (NatTrans.ext (funext h))

section Restrict
variable {B : Type*} [Category.{w} B]
def restrict {s : B ⥤ SingleObj G} (k : B ⥤ C)
    (hk : ∀ {x y : B} (f : x ⟶ y), t.map (k.map f) = s.map f) :
    Lifts t p ⥤ Lifts s p where
  obj F := ⟨k ⋙ F.val,fun f => (F.2 (k.map f)).trans (hk f)⟩
  map η := ⟨Functor.whiskerLeft k η.val,fun x => η.2 (k.obj x)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
end Restrict

section Compare
variable (φ : G →* Q)

def basepoint : Total φ := ⟨(),origin φ⟩
def includedBase : SingleObj G ⥤ Total φ where
  obj _ := basepoint φ
  map g := lift φ g
  map_id _ := (forget φ).map_injective (by rw [(forget φ).map_id]; rfl)
  map_comp f g := (forget φ).map_injective (by rw [(forget φ).map_comp]; rfl)

variable (p)
abbrev descent : Lifts (𝟭 (SingleObj G)) p ⥤ Lifts (forget φ) p :=
  restrict (forget φ) (fun _ => rfl)
abbrev recover : Lifts (forget φ) p ⥤ Lifts (𝟭 (SingleObj G)) p :=
  restrict (includedBase φ) (fun _ => rfl)

def unitComp (F : Lifts (𝟭 (SingleObj G)) p) :
    F ≅ (recover (φ := φ) (p := p)).obj ((descent (φ := φ) (p := p)).obj F) where
  hom := ⟨SingleObj.natTrans (𝟙 _) (fun g => by change F.val.map g ≫ 𝟙 _ = 𝟙 _ ≫ F.val.map g; simp),fun _ => p.map_id _⟩
  inv := ⟨SingleObj.natTrans (𝟙 _) (fun g => by change F.val.map g ≫ 𝟙 _ = 𝟙 _ ≫ F.val.map g; simp),fun _ => p.map_id _⟩
  hom_inv_id := by apply vertical_ext; intro x; exact Category.id_comp _
  inv_hom_id := by apply vertical_ext; intro x; exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
def counitComp (F : Lifts (forget φ) p) :
    (descent (φ := φ) (p := p)).obj ((recover (φ := φ) (p := p)).obj F) ≅ F where
  hom := ⟨{
    app x := F.val.map (lift φ (x := basepoint φ) (y := x) 1)
    naturality x y f := by
      change F.val.map _ ≫ F.val.map _ = F.val.map _ ≫ F.val.map _
      erw [← F.val.map_comp,← F.val.map_comp]
      congr 1
      apply (forget φ).map_injective
      simp only [Functor.map_comp,SingleObj.comp_as_mul]
      change 1 * _ = _ * 1
      simp
      rfl },fun _ => F.2 _⟩
  inv := ⟨{
    app x := F.val.map (lift φ (x := x) (y := basepoint φ) 1)
    naturality x y f := by
      change F.val.map _ ≫ F.val.map _ = F.val.map _ ≫ F.val.map _
      erw [← F.val.map_comp,← F.val.map_comp]
      congr 1
      apply (forget φ).map_injective
      simp only [Functor.map_comp,SingleObj.comp_as_mul]
      change 1 * _ = _ * 1
      simp
      rfl },fun _ => F.2 _⟩
  hom_inv_id := by
    apply vertical_ext
    intro x
    change F.val.map _ ≫ F.val.map _ = 𝟙 _
    erw [← F.val.map_comp, ← F.val.map_id]
    congr 1
    apply (forget φ).map_injective
    rw [(forget φ).map_comp, (forget φ).map_id]
    change (1:G) * 1 = 1
    simp
  inv_hom_id := by
    apply vertical_ext
    intro x
    change F.val.map _ ≫ F.val.map _ = 𝟙 _
    erw [← F.val.map_comp, ← F.val.map_id]
    congr 1
    apply (forget φ).map_injective
    rw [(forget φ).map_comp, (forget φ).map_id]
    change (1:G) * 1 = 1
    simp
/-- Equivalence on sections with varying coefficients over BG. The counit is vertical:
its components are genuine lifts of the *identity* label at every coset. -/
def sectionEquivalence : Lifts (𝟭 (SingleObj G)) p ≌ Lifts (forget φ) p where
  functor := descent p φ
  inverse := recover p φ
  unitIso := NatIso.ofComponents (fun F => unitComp p φ F) (by
    intro F K f
    apply vertical_ext
    intro x
    change f.val.app x ≫ 𝟙 _ = 𝟙 _ ≫ f.val.app x
    simp)
  counitIso := NatIso.ofComponents (fun F => counitComp p φ F) (by
    intro F K f
    apply vertical_ext
    intro x
    exact (f.val.naturality (lift φ (x := basepoint φ) (y := x) 1)).symm)
  functor_unitIso_comp F := by
    apply vertical_ext
    intro x
    change 𝟙 _ ≫ F.val.map (1:G) = 𝟙 _
    exact (Category.id_comp _).trans (F.val.map_id (SingleObj.star G))

/-- The exact U-restriction, on the original fiber and its kernel inclusion. -/
def embedKernel : SingleObj φ.ker ⥤ Total φ :=
  kernel φ ⋙ Grothendieck.ι (action φ) ()

abbrev kernelLabel : SingleObj φ.ker ⥤ SingleObj G := SingleObj.mapHom _ _ φ.ker.subtype

theorem embedKernel_label {x y : SingleObj φ.ker} (g : x ⟶ y) :
    (forget φ).map ((embedKernel φ).map g) = (kernelLabel φ).map g := by
  change (((Grothendieck.ι (action φ) ()).map ((kernel φ).map g)).fiber.hom : G) = (g : φ.ker).val
  dsimp only [Grothendieck.ι]
  erw [lab_comp φ, fiber_eqToHom φ]
  simp
  rfl

abbrev toKernel : Lifts (forget φ) p ⥤ Lifts (kernelLabel φ) p :=
  restrict (embedKernel φ) (embedKernel_label φ)

theorem kernel_restriction (F : Lifts (𝟭 (SingleObj G)) p) {x y : SingleObj φ.ker} (g : x ⟶ y) :
    ((toKernel p φ).obj ((descent p φ).obj F)).val.map g = F.val.map (kernelLabel φ |>.map g) := by
  change F.val.map ((forget φ).map ((embedKernel φ).map g)) = F.val.map _
  rw [embedKernel_label]

end Compare
section Residual
variable (φ : G →* Q) (p : E ⥤ SingleObj G)

/-- Restriction to a single coset fiber, on the actual action groupoid. -/
abbrev fiberFunctor (S : Lifts (forget φ) p) (c : SingleObj Q) :=
  Grothendieck.ι (action φ) c ⋙ S.val

/-- Residual transport is an actual natural transformation, not an action on components. -/
def transport (S : Lifts (forget φ) p) {c d : SingleObj Q} (q : c ⟶ d) :
    fiberFunctor φ p S c ⟶ ((action φ).map q).toFunctor ⋙ fiberFunctor φ p S d :=
  Functor.whiskerRight (Grothendieck.ιNatTrans (F := action φ) q) S.val

theorem transport_vertical (S : Lifts (forget φ) p) {c d : SingleObj Q} (q : c ⟶ d)
    (x : (action φ).obj c) : p.map ((transport φ p S q).app x) = 1 :=
  S.2 ((Grothendieck.ιNatTrans (F := action φ) q).app x)

theorem fiber_label (c : SingleObj Q) {x y : (action φ).obj c} (f : x ⟶ y) :
    (forget φ).map ((Grothendieck.ι (action φ) c).map f) = f.hom := by
  change (((Grothendieck.ι (action φ) c).map f).fiber.hom : G) = f.hom
  dsimp only [Grothendieck.ι]
  erw [lab_comp φ, fiber_eqToHom φ]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Every mixed arrow resolves as residual transport then its original fiber arrow. -/
theorem mixed_factor {x y : Total φ} (f : x ⟶ y) :
    f = (Grothendieck.ιNatTrans (F := action φ) f.base).app x.fiber ≫
      (Grothendieck.ι (action φ) y.base).map f.fiber := by
  apply (forget φ).map_injective
  rw [(forget φ).map_comp, fiber_label]
  change _ = f.fiber.hom * 1
  simp
  rfl

theorem mixed_image (S : Lifts (forget φ) p) {x y : Total φ} (f : x ⟶ y) :
    S.val.map f = (transport φ p S f.base).app x.fiber ≫ (fiberFunctor φ p S y.base).map f.fiber :=
  (congrArg S.val.map (mixed_factor φ f)).trans (S.val.map_comp _ _)

set_option backward.isDefEq.respectTransparency false in
theorem transport_id (S : Lifts (forget φ) p) (c : SingleObj Q) :
    transport φ p S (𝟙 c) = eqToHom (by rw [(action φ).map_id]; rfl) := by
  ext x
  rw [eqToHom_app]
  change S.val.map _ = eqToHom _
  have hx : (Grothendieck.ι (action φ) c).obj x =
      (Grothendieck.ι (action φ) c).obj (((action φ).map (𝟙 c)).toFunctor.obj x) := by
    rw [(action φ).map_id]; rfl
  erw [← eqToHom_map S.val hx]
  apply congrArg S.val.map
  apply (forget φ).map_injective
  rw [eqToHom_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem transport_comp (S : Lifts (forget φ) p) (a b c : SingleObj Q) (q : a ⟶ b) (r : b ⟶ c) :
    transport φ p S (q ≫ r) = transport φ p S q ≫
      Functor.whiskerLeft ((action φ).map q).toFunctor (transport φ p S r) ≫
      eqToHom (by rw [(action φ).map_comp]; rfl) := by
  ext x
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
  change S.val.map _ = S.val.map _ ≫ S.val.map _ ≫ eqToHom _
  have hx : (Grothendieck.ι (action φ) c).obj (((action φ).map r).toFunctor.obj
      (((action φ).map q).toFunctor.obj x)) =
      (Grothendieck.ι (action φ) c).obj (((action φ).map (q ≫ r)).toFunctor.obj x) := by
    rw [(action φ).map_comp]; rfl
  erw [← eqToHom_map S.val hx, ← S.val.map_comp, ← S.val.map_comp]
  apply congrArg S.val.map
  apply (forget φ).map_injective
  rw [(forget φ).map_comp, (forget φ).map_comp, eqToHom_map]
  change (1:G) = (1 * 1) * 1
  simp

variable (fib : ∀ c : SingleObj Q, (action φ).obj c ⥤ E)
  (hom : ∀ {c c' : SingleObj Q} (q : c ⟶ c'), fib c ⟶ ((action φ).map q).toFunctor ⋙ fib c')
  (hid : ∀ c, hom (𝟙 c) = eqToHom (by rw [(action φ).map_id]; rfl))
  (hcomp : ∀ c₁ c₂ c₃ (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃), hom (f ≫ g) =
    hom f ≫ Functor.whiskerLeft ((action φ).map f).toFunctor (hom g) ≫
    eqToHom (by rw [(action φ).map_comp]; rfl))
  (overFib : ∀ c {x y : (action φ).obj c} (f : x ⟶ y), p.map ((fib c).map f) = f.hom)
  (overHom : ∀ {c c' : SingleObj Q} (q : c ⟶ c') (x : (action φ).obj c),
    p.map ((hom q).app x) = 1)

/-- Coherent vertical residual transports and fiberwise lifts reconstruct a genuine
section on the total groupoid. This uses the original coefficient projection. -/
def glue : Lifts (forget φ) p :=
  ⟨Grothendieck.functorFrom fib hom hid hcomp, by
    intro x y f
    change p.map (_ ≫ _) = _
    erw [p.map_comp, overHom, overFib]
    change f.fiber.hom * 1 = f.fiber.hom
    simp⟩

/-- Restrict a genuine section, retain all residual transports, and glue back:
the original section is recovered on every object and arrow, not just up to components. -/
theorem glue_extracted (S : Lifts (forget φ) p) :
    glue φ p (fiberFunctor φ p S) (fun q => transport φ p S q)
      (transport_id φ p S) (transport_comp φ p S)
      (fun c {_ _} f => (S.2 ((Grothendieck.ι (action φ) c).map f)).trans (fiber_label φ c f))
      (fun {_ _} q x => transport_vertical φ p S q x) = S := by
  apply Subtype.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  change _ = 𝟙 _ ≫ S.val.map f ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  exact (mixed_image φ p S f).symm

/-- Gluing restricts to the originally supplied fiberwise functor. The unit components
of mathlib's comparison are identities. -/
def glue_on_fiber (c : SingleObj Q) :
    fiberFunctor φ p (glue φ p fib hom hid hcomp overFib overHom) c ≅ fib c :=
  Grothendieck.ιCompFunctorFrom fib hom hid hcomp c

/-- Gluing retains the actual residual transport, with its prescribed original target. -/
theorem glue_transport {c d : SingleObj Q} (q : c ⟶ d) (x : (action φ).obj c) :
    (transport φ p (glue φ p fib hom hid hcomp overFib overHom) q).app x = (hom q).app x := by
  change _ ≫ (fib d).map (𝟙 _) = _
  rw [(fib d).map_id, Category.comp_id]
  rfl

end Residual

end HigherToposTheory.VariableCosetDescent