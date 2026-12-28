#[preempt_uninstrumented]
//~^ ERROR the `preempt_uninstrumented` attribute is an experimental feature
fn leaf() {}

fn main() {
    leaf();
}
